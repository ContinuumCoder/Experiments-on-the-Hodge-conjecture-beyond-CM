import MumfordUpstream.PairingEndomorphismTwists
import MumfordUpstream.PolarizationTensor
import OAI.AlgebraicGeometry.AbelianVariety.GeometricCup
import OAI.AlgebraicTopology.DeRham.Comparison.ProjectiveHodgeNaturality

/-! The inverse polarization tensor gives an actual rational `(1,1)` class
on the square of the abelian realization. -/

namespace Mumford.PolarizationMixedClass

open CategoryTheory CartesianMonoidalCategory
open OAI.AlgebraicGeometry OAI.AlgebraicTopology
open OAI.AlgebraicGeometry.AbelianVariety.GeometricCup.Constructions.ExteriorCohomology
open OAI.AlgebraicGeometry.AbelianVariety.GeometricProduct.Constructions.ExteriorCohomology
open OAI.AlgebraicGeometry.AbelianVariety.HodgeCharacters.Constructions.ExteriorCohomology
open OAI.AlgebraicGeometry.Albanese.Construction.SegreClosed (abelianProduct)
open OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.Analysis.DifferentialForms.Manifold.Bidegree
open WeightOne.CM PolarizationTensor PairingEndomorphismTwists
open scoped TensorProduct

noncomputable section

private abbrev VQ (A : AbelianVariety) := A.variety.rationalCohomology 1

private abbrev VC (A : AbelianVariety) := Complexification (VQ A)

private abbrev square (A : AbelianVariety) := abelianProduct A A

private abbrev space (A : AbelianVariety) := Betti.Scheme.schemePointSpace A.toOver

private theorem pureCup (A : AbelianVariety) (x y : A.variety.complexCohomology 1)
    (h : x ∈ A.variety.pureBettiSubspace 1 0 ∧ y ∈ A.variety.pureBettiSubspace 0 1 ∨
      x ∈ A.variety.pureBettiSubspace 0 1 ∧ y ∈ A.variety.pureBettiSubspace 1 0) :
    Products.CupCohomology.singularCohomologyCup (space A) 1 1 x y ∈ A.variety.pureBettiSubspace 1 1 := by
  rw [← geometricBettiWedge_eq_cup A, pureBetti_iff_scalarAction]
  intro z
  rw [bettiScalarAction_geometricWedge]
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [(pureBetti_iff_scalarAction A 1 0 x).mp hx z, (pureBetti_iff_scalarAction A 0 1 y).mp hy z]
    simp [geometricBettiWedge_eq_cup, bidegreeCharacter, smul_smul, mul_comm]
  · rw [(pureBetti_iff_scalarAction A 0 1 x).mp hx z, (pureBetti_iff_scalarAction A 1 0 y).mp hy z]
    simp [geometricBettiWedge_eq_cup, bidegreeCharacter, smul_smul]

private abbrev first (A : AbelianVariety) : (square A).toOver ⟶ A.toOver := fst A.toOver A.toOver
private abbrev second (A : AbelianVariety) : (square A).toOver ⟶ A.toOver := snd A.toOver A.toOver

/-- The complex external cup product on the actual square. -/
def complexExternal (A : AbelianVariety) : VC A ⊗[ℂ] VC A →ₗ[ℂ] (square A).variety.complexCohomology 2 :=
  let p := ((square A).variety.complexBettiPullback (first A) 1).hom.comp A.h1ScalarExtension
  let q := ((square A).variety.complexBettiPullback (second A) 1).hom.comp A.h1ScalarExtension
  TensorProduct.lift (((Products.CupCohomology.singularCohomologyCup
    (R := ℂ) (space (square A)) 1 1).comp p).compl₂ q)

@[simp] theorem complexExternal_tmul (A : AbelianVariety) (x y : VC A) :
    complexExternal A (x ⊗ₜ[ℂ] y) = Products.CupCohomology.singularCohomologyCup (space (square A)) 1 1
      ((square A).variety.complexBettiPullback (first A) 1 (A.h1ScalarExtension x))
      ((square A).variety.complexBettiPullback (second A) 1 (A.h1ScalarExtension y)) := rfl

private theorem complexExternal_tmul_pure (A : AbelianVariety) (x y : VC A)
    (h : x ∈ A.h1Holomorphic ∧ y ∈ A.h1Antiholomorphic ∨
      x ∈ A.h1Antiholomorphic ∧ y ∈ A.h1Holomorphic) :
    complexExternal A (x ⊗ₜ[ℂ] y) ∈ (square A).variety.pureBettiSubspace 1 1 := by
  rw [complexExternal_tmul]
  apply pureCup
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact Or.inl ⟨(square A).variety.complexBettiPullback_mem_pureBettiSubspace (first A) 1 0 hx,
      (square A).variety.complexBettiPullback_mem_pureBettiSubspace (second A) 0 1 hy⟩
  · exact Or.inr ⟨(square A).variety.complexBettiPullback_mem_pureBettiSubspace (first A) 0 1 hx,
      (square A).variety.complexBettiPullback_mem_pureBettiSubspace (second A) 1 0 hy⟩

private theorem complexExternal_complexify (A : AbelianVariety) (z : VQ A ⊗[ℚ] VQ A) :
    complexExternal A (complexify z) = (square A).variety.rationalCohomologyInclusion 2 (mixedExternal A A z) := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw =>
    simp only [map_add, hz, hw]
    rfl
  | tmul x y =>
    simp only [complexify_tmul, complexExternal_tmul, AbelianVariety.h1ScalarExtension_tmul, one_smul]
    change _ = (square A).variety.rationalCohomologyInclusion 2
      (Products.CupCohomology.singularCohomologyCup (space (square A)) 1 1
        ((square A).variety.rationalBettiPullback (first A) 1 x)
        ((square A).variety.rationalBettiPullback (second A) 1 y))
    have hi := AbelianVariety.ExteriorCohomologyComplexCup.Constructions.rationalToComplex_cup
      (space (square A)) 1 1 ((square A).variety.rationalBettiPullback (first A) 1 x)
      ((square A).variety.rationalBettiPullback (second A) 1 y)
    change (square A).variety.rationalCohomologyInclusion 2 _ =
      Products.CupCohomology.singularCohomologyCup (R := ℂ) (space (square A)) 1 1
        ((square A).variety.rationalCohomologyInclusion 1 ((square A).variety.rationalBettiPullback (first A) 1 x))
        ((square A).variety.rationalCohomologyInclusion 1 ((square A).variety.rationalBettiPullback (second A) 1 y)) at hi
    have hx := ConcreteCategory.congr_hom ((square A).variety.rationalCohomologyInclusion_pullback (first A) 1) x
    have hy := ConcreteCategory.congr_hom ((square A).variety.rationalCohomologyInclusion_pullback (second A) 1) y
    exact (congrArg₂ (fun a b => Products.CupCohomology.singularCohomologyCup
      (R := ℂ) (space (square A)) 1 1 a b) hx hy).symm.trans hi.symm

variable {U : Type*} [AddCommGroup U] [Module ℚ U]

/-- The mixed component of the inverse trace form is the actual rational
Hodge class on the square; this specifies the divisor class before descent. -/
theorem inversePolarization_mixedClass_hodge (H : WeightOneHodgeStructure U)
    (P : CM.Polarization.WeightOnePolarization H)
    (R : CMKnownResults.CM.HodgeRealization H) :
    let : FiniteDimensional ℚ U := H.finiteDimensional
    let A := R.abelianVariety
    (square A).variety.IsRationalHodgeClass 1 (mixedExternal A A
      (TensorProduct.map R.comparison.toLinearMap R.comparison.toLinearMap
        (inverseTensor P.form P.nondegenerate))) := by
  let : FiniteDimensional ℚ U := H.finiteDimensional
  let A := R.abelianVariety
  let e := R.comparison.toLinearMap
  let X := square A
  let F := (complexExternal A).comp (TensorProduct.map (e.baseChange ℂ) (e.baseChange ℂ))
  have hF : mixedSpan H ≤ (X.variety.pureBettiSubspace 1 1).comap F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, y, hx, rfl⟩
    change complexExternal A (TensorProduct.map (e.baseChange ℂ) (e.baseChange ℂ) (x ⊗ₜ[ℂ] y)) ∈
      X.variety.pureBettiSubspace 1 1
    rw [TensorProduct.map_tmul]
    apply complexExternal_tmul_pure
    rcases hx with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨(R.holomorphic x).mpr hx, (R.antiholomorphic y).mpr hy⟩
    · exact Or.inr ⟨(R.antiholomorphic x).mpr hx, (R.holomorphic y).mpr hy⟩
  change X.variety.rationalCohomologyInclusion 2 (mixedExternal A A
    (TensorProduct.map e e (inverseTensor P.form P.nondegenerate))) ∈ X.variety.pureBettiSubspace 1 1
  rw [← complexExternal_complexify A, complexify_map]
  exact hF (inverseTensor_complexify_mem_mixedSpan H P)

theorem inversePolarization_mixedClass_nonzero [Nontrivial U] (H : WeightOneHodgeStructure U)
    (P : CM.Polarization.WeightOnePolarization H) (R : CMKnownResults.CM.HodgeRealization H) :
    let : FiniteDimensional ℚ U := H.finiteDimensional
    let A := R.abelianVariety
    mixedExternal A A (TensorProduct.map R.comparison.toLinearMap R.comparison.toLinearMap
      (inverseTensor P.form P.nondegenerate)) ≠ 0 := by
  dsimp only
  let : FiniteDimensional ℚ U := H.finiteDimensional
  intro h
  apply inverseTensor_ne_zero P.form P.nondegenerate
  have hs := (mixedExternal_injective R.abelianVariety R.abelianVariety)
    (h.trans (map_zero (mixedExternal R.abelianVariety R.abelianVariety)).symm)
  exact (TensorProduct.congr R.comparison R.comparison).injective
    (hs.trans ((TensorProduct.congr R.comparison R.comparison).map_zero).symm)

#print axioms inversePolarization_mixedClass_hodge
#print axioms inversePolarization_mixedClass_nonzero

end

end Mumford.PolarizationMixedClass
