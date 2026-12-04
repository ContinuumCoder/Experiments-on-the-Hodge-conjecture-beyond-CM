import MumfordUpstream.CurveDivisorHodge
import MumfordUpstream.CurveTransposeComposition
import MumfordUpstream.CurveCupHodge

/-! # Realization of a curve Hodge map by its genuine divisor action -/

namespace Mumford.Betti

open CategoryTheory OAI.AlgebraicGeometry OAI.AlgebraicTopology
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open Products.CupCohomology WeightOne.CM
open Mumford.GeometricCorrespondences Mumford.ExternalCupKoszul Mumford.PolarizationTensor
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private abbrev H₁ (X : Variety) := X.rationalCohomology 1

private def curveContract (C A : Variety) (hC : C.complexDimension = 1) :
    H₁ C ⊗[ℚ] H₁ A →ₗ[ℚ] H₁ C →ₗ[ℚ] H₁ A :=
  (dualTensorHom ℚ (H₁ C) (H₁ A)).comp
    (TensorProduct.map (pairingLinear C 1 1 (by simp [hC])) LinearMap.id)

private theorem curveContract_tmul (C A : Variety) (hC : C.complexDimension = 1)
    (a x : H₁ C) (b : H₁ A) :
    curveContract C A hC (a ⊗ₜ[ℚ] b) x = pairing C 1 1 (by simp [hC]) a x • b := rfl

private theorem curveContract_of_map (C A : Variety) (hC : C.complexDimension = 1)
    (P : LinearMap.BilinForm ℚ (H₁ C)) (hP : P = pairingLinear C 1 1 (by simp [hC]))
    (u : H₁ C →ₗ[ℚ] H₁ A) (z : H₁ C ⊗[ℚ] H₁ C) :
    curveContract C A hC (TensorProduct.map LinearMap.id u z) = u.comp (contract P z) := by
  subst P
  apply LinearMap.ext
  intro x
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply, ha, hb]
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, curveContract_tmul, LinearMap.comp_apply,
      contract_tmul, pairingLinear_apply, map_smul]

/-- A mixed divisor class acts by contraction against the curve cup
pairing, up to the single nonzero rational product normalization and the
Koszul sign from putting the input beside the first factor. -/
private theorem exists_curveDivisor_contraction_factor (C A : Variety)
    [PathConnectedSpace C.analyticSpace] [PathConnectedSpace A.analyticSpace]
    (hC : C.complexDimension = 1) (n : ℕ) (hA : 1 + n = 2 * A.complexDimension) :
    ∃ κ : ℚ, κ ≠ 0 ∧ ∀ (D : RationalDimensionCycle (nativeProduct C A) 1) (z : H₁ C ⊗[ℚ] H₁ A),
      (nativeProduct C A).rationalCycleClass 1 D = nativeExternalCup C A 1 1 z →
      curveDivisorAction C A n hC hA D = (-κ) • curveContract C A hC z := by
  let S := nativeProduct C A
  let f := nativeProductFst C A
  let g := nativeProductSnd C A
  let : PathConnectedSpace S.analyticSpace := projectiveProduct_pathConnected f g (nativeProductLimit C A)
  obtain ⟨κ, hκ, hprod⟩ := exists_product_pairing_factor f g (nativeProductPointIso C A).hom
    (nativeProductPointIso_fst C A) (nativeProductPointIso_snd C A) (nativeProduct_dim C A)
  refine ⟨κ, hκ, ?_⟩
  intro D z hz
  have hS : 3 + n = 2 * S.complexDimension := by
    have hd : S.complexDimension = C.complexDimension + A.complexDimension := nativeProduct_dim C A
    omega
  have hS₁ : 2 + (1 + n) = 2 * S.complexDimension := by omega
  apply LinearMap.ext
  intro x
  apply eq_of_pairing_eq A 1 n hA
  intro b
  change pairing A 1 n hA (pushforward g 3 1 n hS hA
    (singularCohomologyCup (TopCat.of S.analyticSpace) 2 1 (S.rationalCycleClass 1 D) (pullback f 1 x))) b =
      pairing A 1 n hA (((-κ) • curveContract C A hC z) x) b
  change S.rationalCycleClass 1 D = _ at hz
  rw [hz, pairing_pushforward, pairing_cup_assoc S 2 1 n hS hS₁]
  clear hz
  have hTest : singularCohomologyCup (TopCat.of S.analyticSpace) 1 n (pullback f 1 x) (pullback g n b) =
      nativeExternalCup C A 1 n (x ⊗ₜ[ℚ] b) := rfl
  rw [hTest]
  induction z using TensorProduct.inductionOn with
  | add u v hu hv =>
    simp only [map_add, LinearMap.add_apply, LinearMap.smul_apply, ← pairingLinear_apply] at hu hv ⊢
    simp only [smul_add, map_add, LinearMap.add_apply, hu, hv]
  | tmul a c =>
    have hp := hprod 1 1 1 n (by simp [hC]) hA a c x b
    change pairing S 2 (1 + n) hS₁ (nativeExternalCup C A 1 1 (a ⊗ₜ[ℚ] c))
      (nativeExternalCup C A 1 n (x ⊗ₜ[ℚ] b)) = _ at hp
    rw [hp, LinearMap.smul_apply, curveContract_tmul]
    simp only [← pairingLinear_apply, smul_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
      pow_one, neg_mul, one_mul]

/-- A map of canonical weight-one Hodge structures from a curve is the
exact Betti action of a rational divisor. The inverse tensor uses the
actual rational cup form of the curve. -/
theorem exists_curveDivisorAction_of_canonical_weightOne_map (C A : Variety)
    [PathConnectedSpace C.analyticSpace] [PathConnectedSpace A.analyticSpace]
    (hC : C.complexDimension = 1) (n : ℕ) (hA : 1 + n = 2 * A.complexDimension)
    (H : WeightOneHodgeStructure (H₁ C)) (J : WeightOneHodgeStructure (H₁ A))
    (hH : IsCanonicalH1 C H) (hJ : IsCanonicalH1 A J)
    (u : H₁ C →ₗ[ℚ] H₁ A) (hu : IsHodgeMap H J u) :
    ∃ D : RationalDimensionCycle (nativeProduct C A) 1, curveDivisorAction C A n hC hA D = u := by
  let : FiniteDimensional ℚ (H₁ C) := H.finiteDimensional
  let Q : LinearMap.BilinForm ℚ (H₁ C) := pairingLinear C 1 1 (by simp [hC])
  obtain ⟨hQ,hND⟩ := curvePairing_alternating_nondegenerate C hC
  let z := TensorProduct.map LinearMap.id u (inverseTensor Q hND)
  obtain ⟨D, hD⟩ := exists_divisor_of_weightOne_map_of_alternating C A H J hH hJ Q hQ hND
    (curvePairing_holomorphic_isotropic C hC H hH) u hu
  obtain ⟨κ, hκ, hc⟩ := exists_curveDivisor_contraction_factor C A hC n hA
  have hAct := hc D z hD
  have hi : curveContract C A hC z = u := by
    change curveContract C A hC (TensorProduct.map LinearMap.id u _) = u
    rw [curveContract_of_map C A hC Q rfl, contract_inverse, LinearMap.comp_id]
  rw [hi] at hAct
  refine ⟨(-κ)⁻¹ • D, ?_⟩
  apply LinearMap.ext
  intro x
  change rationalGradedCycleAction _ _ 1 1 1 n _ hA ((-κ)⁻¹ • D) x = _
  rw [rationalGradedCycleAction_smul]
  change (-κ)⁻¹ • curveDivisorAction C A n hC hA D x = u x
  rw [hAct, LinearMap.smul_apply, inv_smul_smul₀ (neg_ne_zero.mpr hκ)]

theorem exists_curveDivisorAction_of_weightOne_map (C A : Variety)
    [PathConnectedSpace C.analyticSpace] [PathConnectedSpace A.analyticSpace]
    (hC : C.complexDimension = 1) (n : ℕ) (hA : 1 + n = 2 * A.complexDimension)
    (H : WeightOneHodgeStructure (H₁ C)) (J : WeightOneHodgeStructure (H₁ A))
    (hH : IsCanonicalH1 C H) (hJ : IsCanonicalH1 A J)
    (P : CM.Polarization.WeightOnePolarization H)
    (_hP : P.form = pairingLinear C 1 1 (by simp [hC])) (u : H₁ C →ₗ[ℚ] H₁ A) (hu : IsHodgeMap H J u) :
    ∃ D : RationalDimensionCycle (nativeProduct C A) 1, curveDivisorAction C A n hC hA D = u :=
  exists_curveDivisorAction_of_canonical_weightOne_map C A hC n hA H J hH hJ u hu

#print axioms exists_curveDivisorAction_of_weightOne_map
#print axioms exists_curveDivisorAction_of_canonical_weightOne_map

end

end Mumford.Betti
