import MumfordUpstream.FourSlotExceptionalCycles

/-! # A grouped half-kernel is the cup of two actual weight-five evaluations -/

namespace Mumford.AllPowersPairings

open CategoryTheory CartesianMonoidalCategory
open OAI.AlgebraicGeometry OAI.AlgebraicTopology Products.CupCohomology
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Cohomology.Singular.Functor
open Mumford.AbelianProducts Mumford.GeometricCorrespondences Mumford.MumfordSquare
open Mumford.ExternalCupKoszul
open Mumford.Betti (pointsMap)
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

universe u

private theorem repeatedPair_pullback_external (A : AbelianVariety)
    (x y : A.variety.rationalCohomology 1) :
    evenPullback (repeatedPair A) 1 (nativeExternalCup A.variety A.variety 1 1 (x ⊗ₜ[ℚ] y)) =
      singularCohomologyCup (Betti.Scheme.schemePointSpace A.toOver) 1 1 x y := by
  have h₁ : repeatedPair A ≫ nativeProductFst A.variety A.variety = 𝟙 A.toOver :=
    CartesianMonoidalCategory.lift_fst _ _
  have h₂ : repeatedPair A ≫ nativeProductSnd A.variety A.variety = 𝟙 A.toOver :=
    CartesianMonoidalCategory.lift_snd _ _
  have h := externalCup_pullback (pointsMap (nativeProductFst A.variety A.variety))
    (pointsMap (nativeProductSnd A.variety A.variety)) (pointsMap (repeatedPair A)) 1 1 (x ⊗ₜ[ℚ] y)
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, h₁, h₂] at h
  simp only [CategoryTheory.Functor.map_id] at h
  let T := Betti.Scheme.schemePointSpace A.toOver
  have hc : externalCup (𝟙 T) (𝟙 T) 1 1 (x ⊗ₜ[ℚ] y) = singularCohomologyCup T 1 1 x y := by
    rw [externalCup_tmul, singularCohomologyPullback_id]
    rfl
  exact h.trans hc

/-- For each decomposable summand of the actual crossed tensor expansion,
the degree-ten half-kernel followed by the diagonal is exactly the cup of
the two genuine degree-five Betti evaluations in the original two slots. -/
theorem fourSlot_halfAction_is_cup (A B E : AbelianVariety)
    (hA : A.variety.complexDimension = 4)
    (F : Correspondence (auxiliaryProduct B E).variety A.variety 3 1)
    (F₂ : Correspondence (halfProduct B E 1).variety (square A) 5 1)
    (hF₂ : FourSlotHalfRealization.{u} A B E hA F F₂)
    (K : Type u) [Field K] [Algebra ℚ K] (c : K)
    (x y : (auxiliaryProduct B E).variety.rationalCohomology 5) :
    let S := (auxiliaryProduct B E).variety
    let hY : (square A).complexDimension = 8 := by
      change (nativeProduct A.variety A.variety).complexDimension = 8
      rw [nativeProduct_dim, hA]
    ((evenPullback (repeatedPair A) 1).baseChange K)
      ((F₂.realizedDegreeTen hY).baseChange K
        ((nativeExternalCup S S 5 5).baseChange K (c ⊗ₜ[ℚ] (x ⊗ₜ[ℚ] y)))) =
      c ⊗ₜ[ℚ] singularCohomologyCup (Betti.Scheme.schemePointSpace A.toOver) 1 1
        (F.realizedDegreeFive hA x) (F.realizedDegreeFive hA y) := by
  dsimp only
  have h := DFunLike.congr_fun (hF₂ K) (c ⊗ₜ[ℚ] (x ⊗ₜ[ℚ] y))
  simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, TensorProduct.map_tmul] at h
  refine (congrArg ((evenPullback (repeatedPair A) 1).baseChange K) h).trans ?_
  rw [LinearMap.baseChange_tmul]
  exact congrArg (fun t => c ⊗ₜ[ℚ] t)
    (repeatedPair_pullback_external A (F.realizedDegreeFive hA x) (F.realizedDegreeFive hA y))

#print axioms fourSlot_halfAction_is_cup

end

end Mumford.AllPowersPairings
