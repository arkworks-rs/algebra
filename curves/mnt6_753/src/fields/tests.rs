use crate::*;
use ark_algebra_test_templates::*;
use ark_ff::fields::{models::fp6_2over3::*, quadratic_extension::QuadExtConfig};
use ark_std::{rand::Rng, test_rng};

test_field!(100; fr; Fr; mont_prime_field);
test_field!(100; fq; Fq; mont_prime_field);
test_field!(100; fq3; Fq3);
test_field!(100; fq6; Fq6);

#[test]
fn test_fq3_more() {
    let mut rng = test_rng();
    let mut a: Fq3 = rng.gen();
    assert_eq!(
        a * Fq6Config::NONRESIDUE,
        *<Fp6ConfigWrapper<Fq6Config>>::mul_base_field_by_nonresidue_in_place(&mut a)
    );
}

#[test]
fn test_fq6_cyclotomic_square() {
    use ark_ff::{CyclotomicMultSubgroup, Field};
    use ark_std::{test_rng, UniformRand};

    let mut rng = test_rng();
    for _ in 0..100 {
        let f = Fq6::rand(&mut rng);
        // Map into the cyclotomic subgroup: g = f^((p^3 - 1)(p + 1)).
        let mut g = f;
        g.conjugate_in_place();
        g *= f.inverse().unwrap();
        g *= g.frobenius_map(1);
        assert_eq!(g.cyclotomic_square(), g.square());
        assert_eq!(*g.clone().cyclotomic_square_in_place(), g.square());
    }
}
