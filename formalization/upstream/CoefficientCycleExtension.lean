import MumfordUpstream.CorrespondenceCombinations
import MumfordUpstream.HodgeClosureBaseChange

/-! # Detecting algebraic cycle classes after extending coefficients -/

namespace Mumford.GeometricCorrespondences

open OAI.AlgebraicGeometry
open Mumford.HodgeCircle (extendCoefficients extendCoefficients_tmul)
open scoped TensorProduct

noncomputable section

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- A rational linear map commutes with scalar extension from an embedded field. -/
theorem extendCoefficients_baseChange (k : K →ₐ[ℚ] ℂ)
    {U V : Type*} [AddCommGroup U] [AddCommGroup V] [Module ℚ U] [Module ℚ V]
    (f : U →ₗ[ℚ] V) (a : K ⊗[ℚ] U) :
    extendCoefficients k V (f.baseChange K a) = f.baseChange ℂ (extendCoefficients k U a) := by
  induction a using TensorProduct.inductionOn with
  | tmul c a => simp only [extendCoefficients_tmul, LinearMap.baseChange_tmul]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Complex coefficients may be used to calculate a class over a smaller
field. The calculation detects membership in the range of the rational
cycle class map over the smaller field. -/
theorem coefficientCycleClasses_iff_extendCoefficients (k : K →ₐ[ℚ] ℂ)
    (X : Variety) (p : ℕ) (a : K ⊗[ℚ] X.rationalCohomology (p + p)) :
    a ∈ coefficientCycleClasses K X p ↔
      extendCoefficients k _ a ∈ coefficientCycleClasses ℂ X p := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [extendCoefficients_baseChange]
    exact ⟨_, rfl⟩
  · rintro ⟨c, hc⟩
    obtain ⟨g, hg⟩ := k.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr k.injective)
    let f := X.rationalCycleClass p
    have hleft {U : Type} [AddCommGroup U] [Module ℚ U] (x : K ⊗[ℚ] U) :
        TensorProduct.map g LinearMap.id (extendCoefficients k U x) = x := by
      have hi (s : K) : g (k s) = s := LinearMap.congr_fun hg s
      induction x using TensorProduct.inductionOn with
      | tmul s x => simp only [extendCoefficients_tmul, TensorProduct.map_tmul, LinearMap.id_apply, hi]
      | add x y hx hy => simp only [map_add, hx, hy]
    refine ⟨TensorProduct.map g LinearMap.id c, ?_⟩
    change f.baseChange K (TensorProduct.map g LinearMap.id c) = a
    have h (z : ℂ ⊗[ℚ] _) : f.baseChange K (TensorProduct.map g LinearMap.id z) =
        TensorProduct.map g LinearMap.id (f.baseChange ℂ z) := by
      induction z using TensorProduct.inductionOn with
      | tmul s z => simp only [TensorProduct.map_tmul, LinearMap.baseChange_tmul, LinearMap.id_apply]
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [h, hc]
    exact hleft a

#print axioms coefficientCycleClasses_iff_extendCoefficients

end

end Mumford.GeometricCorrespondences
