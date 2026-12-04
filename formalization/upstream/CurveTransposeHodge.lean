import MumfordUpstream.CurveCorrespondence
import MumfordUpstream.MumfordNativeCycleHodge
import MumfordUpstream.CurveCupHodge
import MumfordUpstream.PolarizationTensor
import OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs
import OAI.AlgebraicGeometry.AbelianVariety.ExteriorCohomologyComplexCup
import OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.CupPurity
import OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.RiemannForm

/-! # Hodge type of the transposed curve correspondence -/

namespace Mumford.Betti.CurveCorrespondence

open CategoryTheory OAI.AlgebraicGeometry OAI.AlgebraicTopology
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication
open WeightOne.CM CohomologyBaseChange.CM Products.CupCohomology
open Cohomology.Singular.RationalComplex
open OAI.AlgebraicGeometry.AbelianVariety.ExteriorCohomologyComplexCup.Constructions
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.CupPurity.CM.Abelian
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.RiemannForm.CM.Abelian
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

private abbrev analytic (X : Variety) := Betti.Scheme.schemePointSpace X.toOver

private abbrev coefficients (X : Variety) (n : ℕ) :=
  singularCohomologyComplexification (analytic X) n

private def complexPull {S T : Variety} (f : S.toOver ⟶ T.toOver) (n : ℕ) :
    Complexification (T.rationalCohomology n) →ₗ[ℂ] S.complexCohomology n :=
  (S.complexBettiPullback f n).hom.comp (coefficients T n)

private theorem complexPull_tmul {S T : Variety} (f : S.toOver ⟶ T.toOver) (n : ℕ)
    (c : ℂ) (u : T.rationalCohomology n) :
    complexPull f n (c ⊗ₜ[ℚ] u) = c • S.rationalCohomologyInclusion n (pullback f n u) := by
  change (S.complexBettiPullback f n).hom (coefficients T n (c ⊗ₜ[ℚ] u)) = _
  rw [singularCohomologyComplexification_tmul, map_smul]
  exact congrArg (c • ·) (ConcreteCategory.congr_hom (S.rationalCohomologyInclusion_pullback f n) u).symm

variable {C X : Variety} (Z : CurveCorrespondence C X)

private def testCup :
    Complexification (C.rationalCohomology 1) →ₗ[ℂ]
      Complexification (X.rationalCohomology 5) →ₗ[ℂ] Z.product.complexCohomology 12 :=
  let cl := Z.product.rationalCohomologyInclusion 6 (Z.product.rationalCycleClass 3 Z.cycle)
  let first := ((singularCohomologyCup (R := ℂ) (analytic Z.product) 1 6).flip cl).comp
    (complexPull Z.first 1)
  ((singularCohomologyCup (R := ℂ) (analytic Z.product) 7 5).comp first).compl₂
    (complexPull Z.second 5)

private def testCupRational (a : C.rationalCohomology 1) (b : X.rationalCohomology 5) :
    Z.product.rationalCohomology 12 :=
  singularCohomologyCup (R := ℚ) (analytic Z.product) 7 5
    (singularCohomologyCup (R := ℚ) (analytic Z.product) 1 6
      (pullback Z.first 1 a) (Z.product.rationalCycleClass 3 Z.cycle)) (pullback Z.second 5 b)

private theorem testCup_tmul (c d : ℂ) (a : C.rationalCohomology 1) (b : X.rationalCohomology 5) :
    Z.testCup (c ⊗ₜ[ℚ] a) (d ⊗ₜ[ℚ] b) =
      (c * d) • Z.product.rationalCohomologyInclusion 12 (Z.testCupRational a b) := by
  change singularCohomologyCup (R := ℂ) (analytic Z.product) 7 5
    (singularCohomologyCup (R := ℂ) (analytic Z.product) 1 6
      (complexPull Z.first 1 (c ⊗ₜ[ℚ] a))
      (Z.product.rationalCohomologyInclusion 6 (Z.product.rationalCycleClass 3 Z.cycle)))
    (complexPull Z.second 5 (d ⊗ₜ[ℚ] b)) = _
  simp only [complexPull_tmul, map_smul, LinearMap.smul_apply, smul_smul]
  rw [mul_comm d c]
  have h₁ := rationalToComplex_cup (analytic Z.product) 1 6
    (pullback Z.first 1 a) (Z.product.rationalCycleClass 3 Z.cycle)
  have h₂ := rationalToComplex_cup (analytic Z.product) 7 5
    (singularCohomologyCup (R := ℚ) (analytic Z.product) 1 6
      (pullback Z.first 1 a) (Z.product.rationalCycleClass 3 Z.cycle)) (pullback Z.second 5 b)
  exact congrArg ((c * d) • ·) (congrArg
    (fun x => singularCohomologyCup (R := ℂ) (analytic Z.product) 7 5 x
      (Z.product.rationalCohomologyInclusion 5 (pullback Z.second 5 b))) h₁.symm |>.trans h₂.symm)

private theorem complex_test_pairing (a : Complexification (C.rationalCohomology 1))
    (b : Complexification (X.rationalCohomology 5)) :
    LinearMap.BilinForm.baseChange ℂ (pairingLinear C 1 1 (by simp [Z.curveDimension]))
      a (Z.transpose.baseChange ℂ b) =
      evaluateComplexOnRationalHomology (analytic Z.product) 12 (Z.testCup a b)
        (rationalFundamental Z.product 12 (by simp [Z.productDimension])) := by
  induction a using TensorProduct.inductionOn with
  | tmul c a =>
    induction b using TensorProduct.inductionOn with
    | tmul d b =>
      rw [LinearMap.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul, Z.testCup_tmul]
      have h := Z.adjoint a b
      rw [show Z.forward a = pushforward Z.second 7 5 5 (by simp [Z.productDimension])
        (by simp [Z.targetDimension]) (singularCohomologyCup (R := ℚ) (analytic Z.product) 1 6
          (pullback Z.first 1 a) (Z.product.rationalCycleClass 3 Z.cycle)) from rfl,
        pairing_pushforward, pairing_eq_evaluate_cup] at h
      exact (congrArg (fun r : ℚ => r • (c * d)) h.symm).trans
        (evaluateComplexOnRationalHomology_smul_rational (analytic Z.product) 12 (c * d)
          (Z.testCupRational a b) (rationalFundamental Z.product 12 (by simp [Z.productDimension]))).symm
    | add a b ha hb =>
      simp only [map_add, ha, hb, LinearMap.add_apply]
  | add a b ha hb =>
    simp only [map_add, ha, hb, LinearMap.add_apply]

private theorem testCup_eq_zero_of_pure (a : Complexification (C.rationalCohomology 1))
    (b : Complexification (X.rationalCohomology 5))
    (ha : coefficients C 1 a ∈ C.pureBettiSubspace 1 0)
    (hb : coefficients X 5 b ∈ X.pureBettiSubspace 3 2) :
    Z.testCup a b = 0 := by
  let Q := Z.product
  let cl := Q.rationalCohomologyInclusion 6 (Q.rationalCycleClass 3 Z.cycle)
  have hcl : cl ∈ Q.pureBettiSubspace 3 3 :=
    Mumford.GeometricCorrespondences.rationalCycleClass_mem_hodge Q 3 Z.cycle
  have h₁ : complexPull Z.first 1 a ∈ Q.pureBettiSubspace 1 0 :=
    Q.complexBettiPullback_mem_pureBettiSubspace Z.first 1 0 ha
  have h₂ : complexPull Z.second 5 b ∈ Q.pureBettiSubspace 3 2 :=
    Q.complexBettiPullback_mem_pureBettiSubspace Z.second 3 2 hb
  let u := singularCohomologyCup (R := ℂ) (analytic Q) 1 6 (complexPull Z.first 1 a) cl
  have hu : u ∈ Q.pureBettiSubspace 4 3 :=
    Kunneth.ProjectiveCupPurity.Constructions.projectiveCup_mem_pure Q 1 0 3 3 _ _ h₁ hcl
  exact pure_top_cup_eq_zero Q 4 3 3 2 (by simp [Q,Z.productDimension]) (by decide) _ _ hu h₂

/-- A transposed algebraic curve correspondence takes the geometric
`(3,2)` part of a fivefold to the holomorphic part of the curve. -/
theorem transpose_mem_canonical_holomorphic (K : WeightOneHodgeStructure (C.rationalCohomology 1))
    (hK : IsCanonicalH1 C K)
    (b : Complexification (X.rationalCohomology 5))
    (hb : coefficients X 5 b ∈ X.pureBettiSubspace 3 2) :
    Z.transpose.baseChange ℂ b ∈ K.holomorphic := by
  let v := Z.transpose.baseChange ℂ b
  let Q : LinearMap.BilinForm ℚ (C.rationalCohomology 1) :=
    pairingLinear C 1 1 (by simp [Z.curveDimension])
  let : FiniteDimensional ℚ (C.rationalCohomology 1) := K.finiteDimensional
  have hv : v ∈ K.holomorphic ⊔ K.antiholomorphic := K.complementary.sup_eq_top ▸ Submodule.mem_top
  obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp hv
  have hIso (y : Complexification (C.rationalCohomology 1)) (hy : y ∈ K.holomorphic)
      (z : Complexification (C.rationalCohomology 1)) (hz : z ∈ K.holomorphic) :
      Q.baseChange ℂ y z = 0 :=
    curvePairing_holomorphic_isotropic C Z.curveDimension K hK y hy z hz
  have hHol (y : Complexification (C.rationalCohomology 1)) (hy : y ∈ K.holomorphic) :
      Q.baseChange ℂ y w = 0 := by
    have hyt : coefficients C 1 y ∈ C.pureBettiSubspace 1 0 := by
      rw [hK.1] at hy
      exact hy
    have htest : Q.baseChange ℂ y v = 0 := (Z.complex_test_pairing y b).trans
      (by rw [Z.testCup_eq_zero_of_pure y b hyt hb,map_zero,LinearMap.zero_apply])
    rw [← huw,map_add,hIso y hy u hu,zero_add] at htest
    exact htest
  have hAnti (y : Complexification (C.rationalCohomology 1)) (hy : y ∈ K.antiholomorphic) :
      Q.baseChange ℂ y w = 0 := by
    have ht := rationalBilin_conjugation Q
      (coefficientConjugation (C.rationalCohomology 1) y) (coefficientConjugation (C.rationalCohomology 1) w)
    rw [coefficientConjugation_involutive,coefficientConjugation_involutive] at ht
    rw [ht]
    rw [hIso _ ((K.conjugate_mem _).mp (by simpa using hy)) _
      ((K.conjugate_mem _).mp (by simpa using hw)),star_zero]
  have hwz : w = 0 := by
    apply Mumford.PolarizationTensor.right_nondegenerate_after_complexification Q
      (curvePairing_alternating_nondegenerate C Z.curveDimension).2
    intro y
    have h : y ∈ K.holomorphic ⊔ K.antiholomorphic := K.complementary.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨a,ha,d,hd,rfl⟩ := Submodule.mem_sup.mp h
    rw [map_add,LinearMap.add_apply,hHol a ha,hAnti d hd,add_zero]
  change v ∈ K.holomorphic
  rw [← huw, hwz, add_zero]
  exact hu

theorem transpose_mem_holomorphic (K : WeightOneHodgeStructure (C.rationalCohomology 1))
    (hK : IsCanonicalH1 C K)
    (P : CM.Polarization.WeightOnePolarization K)
    (_hP : P.form = pairingLinear C 1 1 (by simp [Z.curveDimension]))
    (b : Complexification (X.rationalCohomology 5))
    (hb : coefficients X 5 b ∈ X.pureBettiSubspace 3 2) :
    Z.transpose.baseChange ℂ b ∈ K.holomorphic :=
  Z.transpose_mem_canonical_holomorphic K hK b hb

#print axioms transpose_mem_holomorphic
#print axioms transpose_mem_canonical_holomorphic

end

end Mumford.Betti.CurveCorrespondence
