import MumfordUpstream.HodgeStabilizer
import MumfordUpstream.ActualExteriorPowers
import Mathlib.RingTheory.Flat.Basic

/-! # From the complex Hodge closure to a splitting field

The actual exterior action commutes with extension of coefficients.
Thus the stabilizer test over the complex numbers gives fixedness in an
arbitrary embedded splitting field, where the cycle classes are descended.
-/

namespace Mumford.HodgeCircle

noncomputable section

open Module OAI.AlgebraicGeometry.ComplexMultiplication
open WeightOne.CM
open Mumford.ExteriorSquare Mumford.ExteriorTensor
open scoped TensorProduct

variable {K ι : Type*} [Field K] [Algebra ℚ K] [Fintype ι] [LinearOrder ι]

def extendCoefficients (e : K →ₐ[ℚ] ℂ) (U : Type*) [AddCommGroup U] [Module ℚ U] :
    (K ⊗[ℚ] U) →ₛₗ[e.toRingHom] (ℂ ⊗[ℚ] U) where
  toFun := TensorProduct.map e.toLinearMap LinearMap.id
  map_add' := map_add _
  map_smul' k x := by
    induction x using TensorProduct.inductionOn with
    | tmul c v => simp [TensorProduct.smul_tmul', map_mul]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]

@[simp] theorem extendCoefficients_tmul (e : K →ₐ[ℚ] ℂ) {U : Type*} [AddCommGroup U] [Module ℚ U]
    (k : K) (u : U) : extendCoefficients e U (k ⊗ₜ[ℚ] u) = e k ⊗ₜ[ℚ] u := rfl

private theorem extendCoefficients_injective (e : K →ₐ[ℚ] ℂ) (U : Type*) [AddCommGroup U] [Module ℚ U] :
    Function.Injective (extendCoefficients e U) :=
  TensorProduct.map_injective_of_flat_flat e.toLinearMap LinearMap.id e.injective (fun _ _ h => h)

variable {U : Type*} [AddCommGroup U] [Module ℚ U]

private def onExterior (e : K →ₐ[ℚ] ℂ) (n : ℕ) (b : Basis ι ℚ U) :
    (⋀[K]^n (K ⊗[ℚ] U)) →ₛₗ[e.toRingHom] (⋀[ℂ]^n (ℂ ⊗[ℚ] U)) :=
  (exteriorBaseChange ℂ n b).symm.toLinearMap.comp
    ((extendCoefficients e (⋀[ℚ]^n U)).comp (exteriorBaseChange K n b).toLinearMap)

omit [Fintype ι] in
private theorem exteriorBaseChange_agrees (L : Type*) [Field L] [Algebra ℚ L]
    (n : ℕ) (b : Basis ι ℚ U) [FiniteDimensional ℚ U] :
    exteriorBaseChange L n b = (ExteriorBaseChange.CM.exteriorBaseChangeEquiv L U n).symm := by
  apply ((b.baseChange L).exteriorPower n).ext'
  intro i
  rw [exteriorBaseChange_wedgeBasis]
  apply (ExteriorBaseChange.CM.exteriorBaseChangeEquiv L U n).injective
  rw [LinearEquiv.apply_symm_apply, ExteriorBaseChange.CM.exteriorBaseChangeEquiv_apply]
  simpa only [Basis.baseChange_apply] using ExteriorBaseChange.CM.exteriorBaseChange_basis L U n b i

omit [Fintype ι] in
private theorem onExterior_wedge [FiniteDimensional ℚ U] (e : K →ₐ[ℚ] ℂ) (n : ℕ) (b : Basis ι ℚ U)
    (v : Fin n → K ⊗[ℚ] U) :
    onExterior e n b (exteriorPower.ιMulti K n v) =
      exteriorPower.ιMulti ℂ n (fun i => extendCoefficients e U (v i)) := by
  unfold onExterior
  rw [LinearMap.comp_apply, LinearMap.comp_apply, exteriorBaseChange_agrees, exteriorBaseChange_agrees,
    LinearEquiv.symm_symm]
  have h := ExteriorBaseChange.CM.coefficientMap_exteriorProduct K U n e v
  change extendCoefficients e (⋀[ℚ]^n U)
    ((ExteriorBaseChange.CM.exteriorBaseChangeEquiv K U n).symm (exteriorPower.ιMulti K n v)) =
      (ExteriorBaseChange.CM.exteriorBaseChangeEquiv ℂ U n).symm
        (exteriorPower.ιMulti ℂ n (fun i => extendCoefficients e U (v i))) at h
  exact (congrArg (ExteriorBaseChange.CM.exteriorBaseChangeEquiv ℂ U n) h).trans
    ((ExteriorBaseChange.CM.exteriorBaseChangeEquiv ℂ U n).apply_symm_apply _)

omit [Fintype ι] in
private theorem onExterior_action [FiniteDimensional ℚ U] (e : K →ₐ[ℚ] ℂ) (n : ℕ) (b : Basis ι ℚ U)
    (T : Module.End K (K ⊗[ℚ] U)) (S : Module.End ℂ (ℂ ⊗[ℚ] U))
    (h : ∀ x, extendCoefficients e U (T x) = S (extendCoefficients e U x))
    (x : ⋀[K]^n (K ⊗[ℚ] U)) :
    onExterior e n b (exteriorPower.map n T x) = exteriorPower.map n S (onExterior e n b x) := by
  have he : (onExterior e n b).comp (exteriorPower.map n T) =
      (exteriorPower.map n S).comp (onExterior e n b) := by
    apply ((b.baseChange K).exteriorPower n).ext
    intro i
    simp only [LinearMap.comp_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      exteriorPower.map_apply_ιMulti, onExterior_wedge, Function.comp_apply, h]
    rfl
  exact DFunLike.congr_fun he x

set_option maxRecDepth 4096 in
private theorem splitAction_fixes_of_complex_fixed {A : AbelianVariety} {H : HodgeOne A}
    (C : CupComparison A H) (b : Basis ι ℚ (A.variety.rationalCohomology 1))
    (e : K →ₐ[ℚ] ℂ) (T : Module.End K (extendedH1 K A))
    (S : Module.End ℂ (extendedH1 ℂ A))
    (hTS : ∀ x, extendCoefficients e _ (T x) = S (extendCoefficients e _ x))
    (p : ℕ) (a : A.variety.rationalCohomology (p + p))
    (hfix : let U := A.variety.rationalCohomology 1
      let w := ExteriorBaseChange.CM.exteriorBaseChangeEquiv ℂ U (p + p)
        ((1 : ℂ) ⊗ₜ[ℚ] (C.rational (p + p)).symm a)
      exteriorPower.map (p + p) S w = w) :
    cohomologyAction C (p + p) b T ((1 : K) ⊗ₜ[ℚ] a) = (1 : K) ⊗ₜ[ℚ] a := by
  let U := A.variety.rationalCohomology 1
  let n := p + p
  let _ : FiniteDimensional ℚ U := H.finiteDimensional
  let w := (abelianScalarExterior (K := K) C n b).symm ((1 : K) ⊗ₜ[ℚ] a)
  have hwinj : Function.Injective (onExterior e n b) :=
    ((exteriorBaseChange ℂ n b).symm.injective.comp (extendCoefficients_injective e (⋀[ℚ]^n U))).comp
      (exteriorBaseChange K n b).injective
  have hw : onExterior e n b w = ExteriorBaseChange.CM.exteriorBaseChangeEquiv ℂ U n
      ((1 : ℂ) ⊗ₜ[ℚ] (C.rational n).symm a) := by
    simp only [w, onExterior, abelianScalarExterior, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, ← LinearEquiv.baseChange_symm,
      LinearEquiv.baseChange_tmul, extendCoefficients_tmul, map_one, exteriorBaseChange_agrees, LinearEquiv.symm_symm]
    rfl
  have hT : exteriorPower.map n T w = w := by
    apply hwinj
    rw [onExterior_action e n b T S hTS, hw]
    exact hfix
  change abelianScalarExterior C n b (exteriorPower.map n T w) = _
  rw [hT]
  exact (abelianScalarExterior C n b).apply_symm_apply _

/-- Invariance under the polynomial stabilizer comparison descends to the arithmetic coefficient field. -/
theorem splitAction_fixes_hodge_of_closure {A : AbelianVariety} {H : HodgeOne A}
    (C : CupComparison A H) (b : Basis ι ℚ (A.variety.rationalCohomology 1))
    (e : K →ₐ[ℚ] ℂ) (T : Module.End K (extendedH1 K A))
    (S : Module.End ℂ (extendedH1 ℂ A))
    (hTS : ∀ x, extendCoefficients e _ (T x) = S (extendCoefficients e _ x))
    (hS : endomorphismMatrix (b.baseChange ℂ) S ∈ rationalClosure (circleMatrices H b))
    (p : ℕ) (a : A.variety.rationalCohomology (p + p)) (ha : A.variety.IsRationalHodgeClass p a) :
    cohomologyAction C (p + p) b T ((1 : K) ⊗ₜ[ℚ] a) = (1 : K) ⊗ₜ[ℚ] a := by
  letI := H.finiteDimensional
  exact splitAction_fixes_of_complex_fixed C b e T S hTS p a (rationalHodgeClass_fixed_in_closure C b S hS p a ha)

/-- Invariance under the rational algebraic Hodge group descends to the arithmetic coefficient field. -/
theorem splitAction_fixes_hodge_of_algebraic_group {A : AbelianVariety} {H : HodgeOne A}
    (C : CupComparison A H) (b : Basis ι ℚ (A.variety.rationalCohomology 1))
    (e : K →ₐ[ℚ] ℂ) (T : Module.End K (extendedH1 K A))
    (S : extendedH1 ℂ A ≃ₗ[ℂ] extendedH1 ℂ A)
    (hTS : ∀ x, extendCoefficients e _ (T x) = S (extendCoefficients e _ x))
    (hS : S ∈ rationalAlgebraicHodgeGroup H b)
    (p : ℕ) (a : A.variety.rationalCohomology (p + p)) (ha : A.variety.IsRationalHodgeClass p a) :
    cohomologyAction C (p + p) b T ((1 : K) ⊗ₜ[ℚ] a) = (1 : K) ⊗ₜ[ℚ] a := by
  letI := H.finiteDimensional
  exact splitAction_fixes_of_complex_fixed C b e T S.toLinearMap hTS p a
    (rationalHodgeClass_fixed_in_algebraic_group C b S hS p a ha)

#print axioms splitAction_fixes_hodge_of_closure
#print axioms splitAction_fixes_hodge_of_algebraic_group

end

end Mumford.HodgeCircle
