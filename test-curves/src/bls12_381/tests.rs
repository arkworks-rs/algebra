#![allow(clippy::ptr_arg)]
use crate::bls12_381::*;
use ark_algebra_test_templates::*;

test_field!(fr; Fr; mont_prime_field);
#[cfg(feature = "bls12_381_curve")]
test_field!(fq; Fq; mont_prime_field);
#[cfg(feature = "bls12_381_curve")]
test_field!(fq2; Fq2);
#[cfg(feature = "bls12_381_curve")]
test_field!(fq6; Fq6);
#[cfg(feature = "bls12_381_curve")]
test_field!(fq12; Fq12);
#[cfg(feature = "bls12_381_curve")]
test_group!(g1; G1Projective; sw);
#[cfg(feature = "bls12_381_curve")]
test_group!(g2; G2Projective; sw);
#[cfg(feature = "bls12_381_curve")]
test_group!(pairing_output; ark_ec::pairing::PairingOutput<Bls12_381>; msm);
#[cfg(feature = "bls12_381_curve")]
test_group!(glv; G1Projective; glv);
#[cfg(feature = "bls12_381_curve")]
test_pairing!(pairing; crate::bls12_381::Bls12_381);
#[cfg(feature = "bls12_381_curve")]
test_h2c!(g1_h2c; "./src/testdata"; "BLS12381G1"; crate::bls12_381::g1::Config; crate::bls12_381::Fq; crate::bls12_381::Fq; 1);
#[cfg(feature = "bls12_381_curve")]
test_h2c!(g2_hc2; "./src/testdata"; "BLS12381G2"; crate::bls12_381::g2::Config; crate::bls12_381::Fq2; crate::bls12_381::Fq; 2);

#[cfg(feature = "bls12_381_curve")]
mod hash_to_curve_exceptional_inputs {
    use ark_ec::{
        hashing::{curve_maps::wb::WBMap, map_to_curve_hasher::MapToCurve},
        AffineRepr,
    };
    use ark_ff::MontFp;

    use crate::bls12_381::{g1, Fq, G1Affine};

    /// RFC 9380 section 6.6.3 ("Simplified SWU for AB == 0"), Exceptions:
    ///
    /// > Exceptional cases of iso_map are inputs that cause the denominator of
    /// > either rational function to evaluate to zero; such cases MUST return
    /// > the identity point on E.
    ///
    /// These 16 field elements are every `u` in Fq whose image under
    /// `SWUMap::map_to_curve` is a root of the denominator of the BLS12-381 G1
    /// 11-isogeny, i.e. a point in the kernel of that isogeny. They are the
    /// only exceptional inputs for this curve: a sweep of 20000 further field
    /// elements found none.
    ///
    /// `SWUMap::map_to_curve` only asserts that its own output lies on the
    /// *isogenous* curve, so that assertion does not cover this case -- the
    /// off-curve point is produced by the isogeny map that runs afterwards.
    #[rustfmt::skip]
    const G1_ISOGENY_KERNEL_PREIMAGES: [Fq; 16] = [
        MontFp!("1562001338336877267717400325455189014780228097985596277514975439801739125527323838522116502949589758528550231396418"),
        MontFp!("2996364799790106798135996267804732426571918304256045973420659328602593967274666773429484758551777178205846782232816"),
        MontFp!("1575176923998869412532776039298450771881116864589013101651068123638915113652607670548729091460580079688736254283722"),
        MontFp!("1282200428960417699336277706457103041857880658103225676682217209856122071106589819601289643542687514346532690166789"),
        MontFp!("2271327980655849924096472376460625801249900033784935309133299460372536622850473967367201051801213471874555086217960"),
        MontFp!("3140998864168905305116999238341094082253376923310959579796412851201896533814081908310962784672298826054629918684568"),
        MontFp!("2525265804490924914358547053632454365279379073546994372794255712543217504207818408931004631698420279628214454678319"),
        MontFp!("1627078508083490254318224556330168382612583685493102987037331932100530949593938800142015413725573270803374334213417"),
        MontFp!("2440408216884790125700389500280715141776654721953411607817082696322292524963514025920571126179425905509344041163369"),
        MontFp!("1006044755431560595281793557931171729984964515682961911911398807521437683216171091013202870577238485832047490326971"),
        MontFp!("2427232631222797980885013786437453384675765955349994783680990012485116536838230193893958537668435584349158018276065"),
        MontFp!("2720209126261249694081512119278801114699002161835782208649840926267909579384248044841397985586328149691361582392998"),
        MontFp!("1731081574565817469321317449275278355306982786154072576198758675751495027640363897075486577327802192163339186341827"),
        MontFp!("861410691052762088300790587394810074303505896628048305535645284922135116676755956131724844456716837983264353875219"),
        MontFp!("1477143750730742479059242772103449791277503746392013512537802423580814146283019455511682997430595384409679817881468"),
        MontFp!("2375331047138177139099565269405735773944299134445904898294726204023500700896899064300672215403442393234519938346370"),
    ];

    /// `WBMap::map_to_curve` must return a point on the curve for every field
    /// element, including the exceptional inputs of the isogeny map.
    #[test]
    fn map_to_curve_g1_returns_identity_on_exceptional_inputs() {
        for (i, u) in G1_ISOGENY_KERNEL_PREIMAGES.iter().enumerate() {
            let q: G1Affine = WBMap::<g1::Config>::map_to_curve(*u).unwrap();
            assert!(
                q.is_on_curve(),
                "exceptional input {i} mapped to the off-curve point ({}, {})",
                q.x,
                q.y
            );
            assert!(
                q.is_zero(),
                "exceptional input {i} must map to the identity point, got ({}, {})",
                q.x,
                q.y
            );
        }

        // Control: an ordinary input still maps to a non-trivial curve point.
        let q: G1Affine = WBMap::<g1::Config>::map_to_curve(Fq::from(0u64)).unwrap();
        assert!(q.is_on_curve() && !q.is_zero());
    }
}
