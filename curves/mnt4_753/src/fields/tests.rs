use crate::*;
use ark_algebra_test_templates::*;

test_field!(100; fr; Fr; mont_prime_field);
test_field!(100; fq; Fq; mont_prime_field);
test_field!(100; fq2; Fq2);
test_field!(100; fq4; Fq4);

#[test]
fn test_fq4_cyclotomic_square() {
    use ark_ff::{CyclotomicMultSubgroup, Field};
    use ark_std::{test_rng, UniformRand};

    let mut rng = test_rng();
    for _ in 0..100 {
        let f = Fq4::rand(&mut rng);
        // Map into the cyclotomic subgroup: g = f^(p^2 - 1).
        let mut g = f;
        g.conjugate_in_place();
        g *= f.inverse().unwrap();
        assert_eq!(g.cyclotomic_square(), g.square());
        assert_eq!(*g.clone().cyclotomic_square_in_place(), g.square());
    }
}
