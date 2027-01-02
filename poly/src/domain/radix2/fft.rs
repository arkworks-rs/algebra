// The code below is a port of the excellent library of https://github.com/kwantam/fffft by Riad S. Wahby
// to the arkworks APIs

use crate::domain::{
    radix2::{fft, EvaluationDomain, Radix2EvaluationDomain},
    utils::{bitreverse_permutation_in_place, compute_powers_serial},
    DomainCoeff,
};
use ark_ff::FftField;
use ark_std::vec::*;
#[cfg(feature = "parallel")]
use ark_std::{cfg_iter, cfg_iter_mut, vec};
#[cfg(feature = "parallel")]
use rayon::prelude::*;

#[derive(PartialEq, Eq, Debug)]
enum FFTOrder {
    /// Both the input and the output of the FFT must be in-order.
    II,
    /// The input of the FFT must be in-order, but the output does not have to
    /// be.
    IO,
    /// The input of the FFT can be out of order, but the output must be
    /// in-order.
    OI,
}

impl<F: FftField> Radix2EvaluationDomain<F> {
    /// Degree aware FFT that runs in O(n log d) instead of O(n log n)
    /// Implementation copied from libiop.
    pub(crate) fn degree_aware_fft_in_place<T: DomainCoeff<F>>(&self, coeffs: &mut Vec<T>) {
        if !self.offset.is_one() {
            Self::distribute_powers(&mut *coeffs, self.offset);
        }
        let n = self.size();
        let log_n = self.log_size_of_group;
        let num_coeffs = if coeffs.len().is_power_of_two() {
            coeffs.len()
        } else {
            coeffs.len().checked_next_power_of_two().unwrap()
        };
        let log_d = ark_std::log2(num_coeffs);
        // When the polynomial is of size k*|coset|, for k < 2^i,
        // the first i iterations of Cooley Tukey are easily predictable.
        // This is because they will be combining g(w^2) + wh(w^2), but g or h will always refer
        // to a coefficient that is 0.
        // Therefore those first i rounds have the effect of copying the evaluations into more locations,
        // so we handle this in initialization, and reduce the number of loops that are performing arithmetic.
        // The number of times we copy each initial non-zero element is as below:

        let duplicity_of_initials = 1 << log_n.checked_sub(log_d).expect("domain is too small");

        coeffs.resize(n, T::zero());

        // swap coefficients in place
        for i in 0..num_coeffs as u64 {
            let ri = fft::bitrev(i, log_n);
            if i < ri {
                coeffs.swap(i as usize, ri as usize);
            }
        }

        // duplicate initial values
        if duplicity_of_initials > 1 {
            ark_std::cfg_chunks_mut!(coeffs, duplicity_of_initials).for_each(|chunk| {
                let v = chunk[0];
                chunk[1..].fill(v);
            });
        }

        let start_gap = duplicity_of_initials;
        self.oi_helper(&mut *coeffs, self.group_gen, start_gap);
    }

    #[allow(unused)]
    pub(crate) fn in_order_fft_in_place<T: DomainCoeff<F>>(&self, x_s: &mut [T]) {
        if !self.offset.is_one() {
            Self::distribute_powers(x_s, self.offset);
        }
        self.fft_helper_in_place(x_s, FFTOrder::II);
    }

    pub(crate) fn in_order_ifft_in_place<T: DomainCoeff<F>>(&self, x_s: &mut [T]) {
        self.ifft_helper_in_place(x_s, FFTOrder::II);
        if self.offset.is_one() {
            ark_std::cfg_iter_mut!(x_s).for_each(|val| *val *= self.size_inv);
        } else {
            Self::distribute_powers_and_mul_by_const(x_s, self.offset_inv, self.size_inv);
        }
    }

    fn fft_helper_in_place<T: DomainCoeff<F>>(&self, x_s: &mut [T], ord: FFTOrder) {
        let log_len = ark_std::log2(x_s.len());

        if ord == FFTOrder::OI {
            self.oi_helper(x_s, self.group_gen, 1);
        } else {
            self.io_helper(x_s, self.group_gen);
        }

        if ord == FFTOrder::II {
            derange(x_s, log_len);
        }
    }

    // Handles doing an IFFT with handling of being in order and out of order.
    // The results here must all be divided by |x_s|,
    // which is left up to the caller to do.
    fn ifft_helper_in_place<T: DomainCoeff<F>>(&self, x_s: &mut [T], ord: FFTOrder) {
        let log_len = ark_std::log2(x_s.len());

        if ord == FFTOrder::II {
            derange(x_s, log_len);
        }

        if ord == FFTOrder::IO {
            self.io_helper(x_s, self.group_gen_inv);
        } else {
            self.oi_helper(x_s, self.group_gen_inv, 1);
        }
    }

    /// Computes the first `self.size / 2` roots of unity for the entire domain.
    /// e.g. for the domain [1, g, g^2, ..., g^{n - 1}], it computes
    // [1, g, g^2, ..., g^{(n/2) - 1}]
    #[cfg(not(feature = "parallel"))]
    pub(super) fn roots_of_unity(&self, root: F) -> Vec<F> {
        compute_powers_serial((self.size as usize) / 2, root)
    }

    /// Computes the first `self.size / 2` roots of unity.
    #[cfg(feature = "parallel")]
    pub(super) fn roots_of_unity(&self, root: F) -> Vec<F> {
        // TODO: check if this method can replace parallel compute powers.
        let log_size = ark_std::log2(self.size as usize);
        // early exit for short inputs
        if log_size <= LOG_ROOTS_OF_UNITY_PARALLEL_SIZE {
            compute_powers_serial((self.size as usize) / 2, root)
        } else {
            let mut temp = root;
            // w, w^2, w^4, w^8, ..., w^(2^(log_size - 1))
            let log_powers: Vec<F> = (0..(log_size - 1))
                .map(|_| {
                    let old_value = temp;
                    temp.square_in_place();
                    old_value
                })
                .collect();

            // allocate the return array and start the recursion
            let mut powers = vec![F::zero(); 1 << (log_size - 1)];
            Self::roots_of_unity_recursive(&mut powers, &log_powers);
            powers
        }
    }

    #[cfg(feature = "parallel")]
    fn roots_of_unity_recursive(out: &mut [F], log_powers: &[F]) {
        assert_eq!(out.len(), 1 << log_powers.len());
        // base case: just compute the powers sequentially,
        // g = log_powers[0], out = [1, g, g^2, ...]
        if log_powers.len() <= LOG_ROOTS_OF_UNITY_PARALLEL_SIZE as usize {
            out[0] = F::one();
            for idx in 1..out.len() {
                out[idx] = out[idx - 1] * log_powers[0];
            }
            return;
        }

        // recursive case:
        // 1. split log_powers in half
        let (lr_lo, lr_hi) = log_powers.split_at(log_powers.len().div_ceil(2));
        let mut scr_lo = vec![F::default(); 1 << lr_lo.len()];
        let mut scr_hi = vec![F::default(); 1 << lr_hi.len()];
        // 2. compute each half individually
        rayon::join(
            || Self::roots_of_unity_recursive(&mut scr_lo, lr_lo),
            || Self::roots_of_unity_recursive(&mut scr_hi, lr_hi),
        );
        // 3. recombine halves
        // At this point, out is a blank slice.
        out.par_chunks_mut(scr_lo.len())
            .zip(&scr_hi)
            .for_each(|(out_chunk, scr_hi)| {
                for (out_elem, scr_lo) in out_chunk.iter_mut().zip(&scr_lo) {
                    *out_elem = *scr_hi * scr_lo;
                }
            });
    }

    #[inline(always)]
    fn butterfly_fn_io<T: DomainCoeff<F>>(((lo, hi), root): ((&mut T, &mut T), &F)) {
        let mut neg = *lo;
        neg -= *hi;

        *lo += *hi;

        *hi = neg;
        *hi *= *root;
    }

    #[inline(always)]
    fn butterfly_fn_oi<T: DomainCoeff<F>>(((lo, hi), root): ((&mut T, &mut T), &F)) {
        *hi *= *root;

        let mut neg = *lo;
        neg -= *hi;

        *lo += *hi;

        *hi = neg;
    }

    #[inline(always)]
    fn butterfly_fn_identity<T: DomainCoeff<F>>(lo: &mut T, hi: &mut T) {
        let mut neg = *lo;
        neg -= *hi;
        *lo += *hi;
        *hi = neg;
    }

    /// Runs one butterfly stage on a single chunk of length `2 * gap`, skipping
    /// the identity-twiddle multiplication at `j == 0` (`roots[0] == 1`).
    #[inline(always)]
    fn apply_stage<T: DomainCoeff<F>, G: Fn(((&mut T, &mut T), &F)) + Copy + Sync + Send>(
        g: G,
        cxi: &mut [T],
        roots: &[F],
        step: usize,
        gap: usize,
        #[cfg(feature = "parallel")] max_threads: usize,
    ) {
        let (lo, hi) = cxi.split_at_mut(gap);
        Self::butterfly_fn_identity(&mut lo[0], &mut hi[0]);
        if gap <= 1 {
            return;
        }
        #[cfg(feature = "parallel")]
        if gap > MIN_GAP_SIZE_FOR_PARALLELIZATION && max_threads > 1 {
            if step == 1 {
                cfg_iter_mut!(lo[1..])
                    .zip(&mut hi[1..])
                    .zip(&roots[1..gap])
                    .for_each(g);
            } else {
                cfg_iter_mut!(lo[1..])
                    .zip(&mut hi[1..])
                    .zip(cfg_iter!(roots[step..]).step_by(step))
                    .for_each(g);
            }
            return;
        }
        if step == 1 {
            lo[1..]
                .iter_mut()
                .zip(&mut hi[1..])
                .zip(&roots[1..gap])
                .for_each(g);
        } else {
            lo[1..]
                .iter_mut()
                .zip(&mut hi[1..])
                .zip(roots[step..].iter().step_by(step))
                .for_each(g);
        }
    }

    /// Builds a flat stage-packed root table for an L1 sub-FFT of length `block_size`.
    /// For each stage `gap = 2, 4, 8, ..., block_size / 2`, its `gap` roots sit
    /// contiguously at `table[gap..2 * gap]` (`table[gap + j] = w_{2*gap}^j`), so
    /// every sub-FFT stage iterates with unit stride and zero `StepBy` overhead.
    fn build_stage_roots(roots_cache: &[F], block_size: usize) -> Vec<F> {
        let mut table = Vec::with_capacity(block_size);
        if block_size < 2 {
            return table;
        }
        // Indices 0 and 1 are unused sentinel slots so stage `gap` lives at `table[gap..2*gap]`.
        table.push(F::one());
        table.push(F::one());
        let mut gap = 2usize;
        while gap < block_size {
            let stride = roots_cache.len() / gap;
            for j in 0..gap {
                table.push(roots_cache[j * stride]);
            }
            gap *= 2;
        }
        table
    }

    /// Fused DIF stages `gap == 2` and `gap == 1` over 4-element chunks.
    #[inline]
    fn io_fused_gap2_gap1<T: DomainCoeff<F>>(xi: &mut [T], w4: F) {
        for c in xi.as_chunks_mut::<4>().0 {
            let x0 = c[0];
            let x1 = c[1];
            let x2 = c[2];
            let x3 = c[3];

            let mut a0 = x0;
            a0 += x2;
            let mut a2 = x0;
            a2 -= x2;

            let mut a1 = x1;
            a1 += x3;
            let mut a3 = x1;
            a3 -= x3;
            a3 *= w4;

            let mut y0 = a0;
            y0 += a1;
            let mut y1 = a0;
            y1 -= a1;

            let mut y2 = a2;
            y2 += a3;
            let mut y3 = a2;
            y3 -= a3;

            c[0] = y0;
            c[1] = y1;
            c[2] = y2;
            c[3] = y3;
        }
    }

    /// Specialized DIF `gap == 4` stage with 3 loop-invariant twiddles `(w8_1, w8_2, w8_3)`.
    #[inline]
    fn io_gap4<T: DomainCoeff<F>>(xi: &mut [T], w1: F, w2: F, w3: F) {
        for c in xi.as_chunks_mut::<8>().0 {
            let (lo, hi) = c.split_at_mut(4);
            Self::butterfly_fn_identity(&mut lo[0], &mut hi[0]);
            Self::butterfly_fn_io(((&mut lo[1], &mut hi[1]), &w1));
            Self::butterfly_fn_io(((&mut lo[2], &mut hi[2]), &w2));
            Self::butterfly_fn_io(((&mut lo[3], &mut hi[3]), &w3));
        }
    }

    /// Depth-first DIF sub-FFT for an L1-sized chunk using stage-packed roots.
    fn io_sub_fft<T: DomainCoeff<F>>(chunk: &mut [T], stage_roots: &[F]) {
        let mut gap = chunk.len() / 2;
        while gap >= 8 {
            let roots = &stage_roots[gap..2 * gap];
            for cxi in chunk.chunks_exact_mut(2 * gap) {
                let (lo, hi) = cxi.split_at_mut(gap);
                Self::butterfly_fn_identity(&mut lo[0], &mut hi[0]);
                lo[1..]
                    .iter_mut()
                    .zip(&mut hi[1..])
                    .zip(&roots[1..])
                    .for_each(Self::butterfly_fn_io);
            }
            gap /= 2;
        }
        if gap == 4 {
            Self::io_gap4(chunk, stage_roots[5], stage_roots[6], stage_roots[7]);
            gap = 2;
        }
        if gap == 2 {
            Self::io_fused_gap2_gap1(chunk, stage_roots[3]);
        } else if gap == 1 {
            let (lo, hi) = chunk.split_at_mut(1);
            Self::butterfly_fn_identity(&mut lo[0], &mut hi[0]);
        }
    }

    /// Fused DIT stages `gap == 1` and `gap == 2` over 4-element chunks.
    #[inline]
    fn oi_fused_gap1_gap2<T: DomainCoeff<F>>(xi: &mut [T], w4: F) {
        for c in xi.as_chunks_mut::<4>().0 {
            let x0 = c[0];
            let x1 = c[1];
            let x2 = c[2];
            let x3 = c[3];

            let mut a0 = x0;
            a0 += x1;
            let mut a1 = x0;
            a1 -= x1;

            let mut a2 = x2;
            a2 += x3;
            let mut a3 = x2;
            a3 -= x3;
            a3 *= w4;

            let mut y0 = a0;
            y0 += a2;
            let mut y2 = a0;
            y2 -= a2;

            let mut y1 = a1;
            y1 += a3;
            let mut y3 = a1;
            y3 -= a3;

            c[0] = y0;
            c[1] = y1;
            c[2] = y2;
            c[3] = y3;
        }
    }

    /// Specialized DIT `gap == 4` stage with 3 loop-invariant twiddles `(w8_1, w8_2, w8_3)`.
    #[inline]
    fn oi_gap4<T: DomainCoeff<F>>(xi: &mut [T], w1: F, w2: F, w3: F) {
        for c in xi.as_chunks_mut::<8>().0 {
            let (lo, hi) = c.split_at_mut(4);
            Self::butterfly_fn_identity(&mut lo[0], &mut hi[0]);
            Self::butterfly_fn_oi(((&mut lo[1], &mut hi[1]), &w1));
            Self::butterfly_fn_oi(((&mut lo[2], &mut hi[2]), &w2));
            Self::butterfly_fn_oi(((&mut lo[3], &mut hi[3]), &w3));
        }
    }

    /// Depth-first DIT sub-FFT for an L1-sized chunk using stage-packed roots.
    fn oi_sub_fft<T: DomainCoeff<F>>(chunk: &mut [T], stage_roots: &[F], start_gap: usize) {
        let len = chunk.len();
        let mut gap = start_gap;
        if gap == 1 {
            if len >= 4 {
                Self::oi_fused_gap1_gap2(chunk, stage_roots[3]);
                gap = 4;
            } else if len == 2 {
                let (lo, hi) = chunk.split_at_mut(1);
                Self::butterfly_fn_identity(&mut lo[0], &mut hi[0]);
                return;
            } else {
                return;
            }
        }
        if gap == 4 && len >= 8 {
            Self::oi_gap4(chunk, stage_roots[5], stage_roots[6], stage_roots[7]);
            gap = 8;
        }
        while gap < len {
            let roots = &stage_roots[gap..2 * gap];
            for cxi in chunk.chunks_exact_mut(2 * gap) {
                let (lo, hi) = cxi.split_at_mut(gap);
                Self::butterfly_fn_identity(&mut lo[0], &mut hi[0]);
                lo[1..]
                    .iter_mut()
                    .zip(&mut hi[1..])
                    .zip(&roots[1..])
                    .for_each(Self::butterfly_fn_oi);
            }
            gap *= 2;
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn io_recursive<T: DomainCoeff<F>>(
        xi: &mut [T],
        roots: &[F],
        step: usize,
        l2_roots: &[F],
        stage_roots: &[F],
        #[cfg(feature = "parallel")] max_threads: usize,
    ) {
        let len = xi.len();
        if len <= SUB_FFT_SIZE {
            Self::io_sub_fft(xi, stage_roots);
            return;
        }
        let (active_roots, active_step) = if len <= L2_BLOCK_SIZE && !l2_roots.is_empty() {
            (l2_roots, L2_BLOCK_SIZE / len)
        } else {
            (roots, step)
        };
        let gap = len / 2;
        Self::apply_stage(
            Self::butterfly_fn_io,
            xi,
            active_roots,
            active_step,
            gap,
            #[cfg(feature = "parallel")]
            max_threads,
        );
        let (lo, hi) = xi.split_at_mut(gap);
        let next_step = active_step * 2;
        #[cfg(feature = "parallel")]
        if gap >= MIN_INPUT_SIZE_FOR_PARALLELIZATION {
            let child_threads = max_threads / 2;
            rayon::join(
                || {
                    Self::io_recursive(
                        lo,
                        active_roots,
                        next_step,
                        l2_roots,
                        stage_roots,
                        child_threads,
                    )
                },
                || {
                    Self::io_recursive(
                        hi,
                        active_roots,
                        next_step,
                        l2_roots,
                        stage_roots,
                        max_threads - child_threads,
                    )
                },
            );
            return;
        }
        Self::io_recursive(
            lo,
            active_roots,
            next_step,
            l2_roots,
            stage_roots,
            #[cfg(feature = "parallel")]
            1,
        );
        Self::io_recursive(
            hi,
            active_roots,
            next_step,
            l2_roots,
            stage_roots,
            #[cfg(feature = "parallel")]
            1,
        );
    }

    #[allow(clippy::too_many_arguments)]
    fn oi_recursive<T: DomainCoeff<F>>(
        xi: &mut [T],
        roots: &[F],
        step: usize,
        l2_roots: &[F],
        stage_roots: &[F],
        start_gap: usize,
        #[cfg(feature = "parallel")] max_threads: usize,
    ) {
        let len = xi.len();
        if start_gap >= len {
            return;
        }
        if len <= SUB_FFT_SIZE {
            Self::oi_sub_fft(xi, stage_roots, start_gap);
            return;
        }
        let (active_roots, active_step) = if len <= L2_BLOCK_SIZE && !l2_roots.is_empty() {
            (l2_roots, L2_BLOCK_SIZE / len)
        } else {
            (roots, step)
        };
        let gap = len / 2;
        if start_gap < gap {
            let (lo, hi) = xi.split_at_mut(gap);
            let next_step = active_step * 2;
            #[cfg(feature = "parallel")]
            if gap >= MIN_INPUT_SIZE_FOR_PARALLELIZATION {
                let child_threads = max_threads / 2;
                rayon::join(
                    || {
                        Self::oi_recursive(
                            lo,
                            active_roots,
                            next_step,
                            l2_roots,
                            stage_roots,
                            start_gap,
                            child_threads,
                        )
                    },
                    || {
                        Self::oi_recursive(
                            hi,
                            active_roots,
                            next_step,
                            l2_roots,
                            stage_roots,
                            start_gap,
                            max_threads - child_threads,
                        )
                    },
                );
            } else {
                Self::oi_recursive(
                    lo,
                    active_roots,
                    next_step,
                    l2_roots,
                    stage_roots,
                    start_gap,
                    1,
                );
                Self::oi_recursive(
                    hi,
                    active_roots,
                    next_step,
                    l2_roots,
                    stage_roots,
                    start_gap,
                    1,
                );
            }
            #[cfg(not(feature = "parallel"))]
            {
                Self::oi_recursive(
                    lo,
                    active_roots,
                    next_step,
                    l2_roots,
                    stage_roots,
                    start_gap,
                );
                Self::oi_recursive(
                    hi,
                    active_roots,
                    next_step,
                    l2_roots,
                    stage_roots,
                    start_gap,
                );
            }
        }
        Self::apply_stage(
            Self::butterfly_fn_oi,
            xi,
            active_roots,
            active_step,
            gap,
            #[cfg(feature = "parallel")]
            max_threads,
        );
    }

    fn build_l2_roots(roots_cache: &[F], len: usize) -> Vec<F> {
        if len <= L2_BLOCK_SIZE {
            return Vec::new();
        }
        let half = L2_BLOCK_SIZE / 2;
        let stride = roots_cache.len() / half;
        let mut l2 = Vec::with_capacity(half);
        for j in 0..half {
            l2.push(roots_cache[j * stride]);
        }
        l2
    }

    fn io_helper<T: DomainCoeff<F>>(&self, xi: &mut [T], root: F) {
        if xi.len() <= 1 {
            return;
        }
        let roots = self.roots_of_unity(root);
        let block_size = xi.len().min(SUB_FFT_SIZE);
        let stage_roots = Self::build_stage_roots(&roots, block_size);
        let l2_roots = Self::build_l2_roots(&roots, xi.len());

        Self::io_recursive(
            xi,
            &roots,
            1,
            &l2_roots,
            &stage_roots,
            #[cfg(feature = "parallel")]
            rayon::current_num_threads(),
        );
    }

    fn oi_helper<T: DomainCoeff<F>>(&self, xi: &mut [T], root: F, start_gap: usize) {
        if xi.len() <= 1 || start_gap >= xi.len() {
            return;
        }
        let roots = self.roots_of_unity(root);
        let block_size = xi.len().min(SUB_FFT_SIZE);
        let stage_roots = if start_gap < block_size {
            Self::build_stage_roots(&roots, block_size)
        } else {
            Vec::new()
        };
        let l2_roots = if start_gap < L2_BLOCK_SIZE {
            Self::build_l2_roots(&roots, xi.len())
        } else {
            Vec::new()
        };

        Self::oi_recursive(
            xi,
            &roots,
            1,
            &l2_roots,
            &stage_roots,
            start_gap,
            #[cfg(feature = "parallel")]
            rayon::current_num_threads(),
        );
    }
}

/// Depth-first L1-cache-blocked sub-FFT size (512 elements = 16 KiB for 32-byte Fr,
/// plus <= 16 KiB for stage-packed roots, fitting in L1d).
const SUB_FFT_SIZE: usize = 1 << 9;

/// L2-resident root-table switch size (4096 elements -> 2048 roots = 64 KiB for Fr).
const L2_BLOCK_SIZE: usize = 1 << 12;

/// The minimum size of a chunk at which parallelization of `butterfly`s is
/// beneficial. This value was chosen empirically.
#[cfg(feature = "parallel")]
const MIN_GAP_SIZE_FOR_PARALLELIZATION: usize = 1 << 10;

/// The minimum size of a chunk at which parallelization of `butterfly`s is
/// beneficial. This value was chosen empirically.
#[cfg(feature = "parallel")]
const MIN_INPUT_SIZE_FOR_PARALLELIZATION: usize = 1 << 10;

// minimum size at which to parallelize.
#[cfg(feature = "parallel")]
const LOG_ROOTS_OF_UNITY_PARALLEL_SIZE: u32 = 7;

#[inline]
const fn bitrev(a: u64, log_len: u32) -> u64 {
    a.reverse_bits().wrapping_shr(64 - log_len)
}

fn derange<T>(xi: &mut [T], log_len: u32) {
    if log_len <= 32 {
        bitreverse_permutation_in_place(xi, log_len);
        return;
    }
    for idx in 1..(xi.len() as u64 - 1) {
        let ridx = bitrev(idx, log_len);
        if idx < ridx {
            xi.swap(idx as usize, ridx as usize);
        }
    }
}
