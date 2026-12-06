import MumfordUpstream.CyclicPeriodPrimitiveCupTransport
import MumfordUpstream.CyclicPeriodPrimitiveFieldCharacters
import MumfordUpstream.IntegralProjectiveTargetFiltration

/-! Comparison of compact rational Poincaré cup with the literal native
complex cup and its Kähler trace. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Module Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.WeightOne.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CohomologyBaseChange.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.KahlerTopTrace.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.BettiConjugation.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.RationalCup.CM.Construction
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Products.CupCohomology
open MumfordUpstream.IntegralProjectiveAlgebraicFilteredImage
open scoped TensorProduct

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev V := compactPeriodVariety b p hp
private abbrev X := schemePointSpace (V b p hp).toOver

/-- The rational compact Poincaré trace, extended to the actual top
complex Betti cohomology by the canonical coefficient equivalence. -/
def compactPeriodComplexPoincareTrace : (V b p hp).complexCohomology 2 →ₗ[ℂ] ℂ :=
  (TensorProduct.AlgebraTensorModule.rid ℚ ℂ ℂ).toLinearMap.comp
    (((compactPeriodRationalTopTrace b p hp).baseChange ℂ).comp
      (bettiComplexificationEquiv (V b p hp) 2).symm.toLinearMap)

@[simp] theorem compactPeriodComplexPoincareTrace_rational (x : (V b p hp).rationalCohomology 2) :
    compactPeriodComplexPoincareTrace b p hp ((V b p hp).rationalCohomologyInclusion 2 x) =
      (compactPeriodRationalTopTrace b p hp x : ℂ) := by
  let C := V b p hp
  let e := bettiComplexificationEquiv C 2
  have he : e ((1 : ℂ) ⊗ₜ[ℚ] x) = C.rationalCohomologyInclusion 2 x := by
    change singularCohomologyComplexification (X b p hp) 2 ((1 : ℂ) ⊗ₜ[ℚ] x) = _
    rw [singularCohomologyComplexification_tmul, one_smul]
    rfl
  change (TensorProduct.AlgebraTensorModule.rid ℚ ℂ ℂ)
    ((compactPeriodRationalTopTrace b p hp).baseChange ℂ (e.symm (C.rationalCohomologyInclusion 2 x))) = _
  rw [← he, e.symm_apply_apply, LinearMap.baseChange_tmul]
  simp

private theorem compactPeriodFubiniStudyTopTrace_ne_zero : fubiniStudyTopTrace (V b p hp) 0 ≠ 0 := by
  let C := V b p hp
  let j := Chains.singularCohomologyRestrictScalarsIso (algebraMap ℚ ℂ) (ModuleCat.of ℂ ℂ) (X b p hp) 1
  obtain ⟨x,hx,hF,_,_⟩ := exists_compactFirstInverseDeckHodgeClass b p hp
  let u : C.complexCohomology 1 := j.toLinearEquiv x
  have hu : u ≠ 0 := fun h => hx (j.toLinearEquiv.injective (h.trans (map_zero j.toLinearEquiv).symm))
  have hH : u ∈ C.pureBettiSubspace 1 0 := integralProjectiveBetti_H1_targetFiltration_le_pure C hF
  have h := compactPeriodCupForm_positive b p hp u hH hu
  intro hz
  simp [compactPeriodCupForm, hz] at h

/-- Actual Poincaré and Kähler traces on the same top complex Betti group
are proportional by a nonzero real scalar. -/
theorem compactPeriodComplexPoincareTrace_scale :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ v : (V b p hp).complexCohomology 2,
      compactPeriodComplexPoincareTrace b p hp v = (c : ℂ) * fubiniStudyTopTrace (V b p hp) 0 v := by
  let C := V b p hp
  let e := bettiComplexificationEquiv C 2
  let T := fubiniStudyTopTrace C 0
  let Q := compactPeriodComplexPoincareTrace b p hp
  have hd := compactPeriodRationalH2_finrank b p hp
  let : FiniteDimensional ℚ (C.rationalCohomology 2) := rationalCohomology_finiteDimensional C 2
  have hDim : finrank ℂ (C.complexCohomology 2) = 1 := by
    rw [← e.finrank_eq, Module.finrank_baseChange (R := ℂ) (S := ℚ) (M' := C.rationalCohomology 2)]
    exact hd
  obtain ⟨x,hx,_⟩ := finrank_eq_one_iff'.mp hd
  let u := C.rationalCohomologyInclusion 2 x
  have hu : u ≠ 0 := fun h => hx (C.rationalCohomologyInclusion_injective 2 (h.trans (map_zero _).symm))
  have hTu : T u ≠ 0 := by
    intro hz
    apply compactPeriodFubiniStudyTopTrace_ne_zero b p hp
    apply LinearMap.ext
    intro y
    obtain ⟨s,rfl⟩ := (finrank_eq_one_iff_of_nonzero' u hu).mp hDim y
    change T (s • u) = 0
    rw [map_smul, hz, smul_zero]
  have hQu : Q u ≠ 0 := by
    change compactPeriodComplexPoincareTrace b p hp ((V b p hp).rationalCohomologyInclusion 2 x) ≠ 0
    rw [compactPeriodComplexPoincareTrace_rational, Rat.cast_ne_zero]
    intro hz
    exact hx (compactPeriodRationalTopTrace_injective b p hp (hz.trans (map_zero _).symm))
  have hti : (T u).im = 0 := fubiniStudyTopTrace_rational_real C 0 x
  have hqi : (Q u).im = 0 := by
    change (compactPeriodComplexPoincareTrace b p hp ((V b p hp).rationalCohomologyInclusion 2 x)).im = 0
    rw [compactPeriodComplexPoincareTrace_rational]
    simp
  have hTreal : ((T u).re : ℂ) = T u := Complex.ext (by simp) (by simp [hti])
  have hQreal : ((Q u).re : ℂ) = Q u := Complex.ext (by simp) (by simp [hqi])
  have hTr : (T u).re ≠ 0 := fun hz => hTu (hTreal.symm.trans (by simp [hz]))
  have hQr : (Q u).re ≠ 0 := fun hz => hQu (hQreal.symm.trans (by simp [hz]))
  let c := (Q u).re / (T u).re
  have hc : (c : ℂ) * T u = Q u := by
    dsimp [c]
    rw [Complex.ofReal_div, hQreal, hTreal, div_mul_cancel₀ _ hTu]
  refine ⟨c,div_ne_zero hQr hTr,?_⟩
  intro v
  obtain ⟨s,rfl⟩ := (finrank_eq_one_iff_of_nonzero' u hu).mp hDim v
  change Q (s • u) = (c : ℂ) * T (s • u)
  simp only [map_smul, smul_eq_mul]
  rw [mul_left_comm (c : ℂ), hc]

variable (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

private abbrev P := compactPeriodRationalPrimitiveProjector b p hp ζ hζ
private abbrev J := compactPrimitiveBettiInclusion b p hp ζ hζ

@[simp] theorem compactPrimitiveBettiInclusion_tmul (r : ℂ) (x : (P b p hp ζ hζ).range) :
    J b p hp ζ hζ (r ⊗ₜ[ℚ] x) = r • (V b p hp).rationalCohomologyInclusion 1 x.val := by
  let e := bettiComplexificationEquiv (V b p hp) 1
  let i := (P b p hp ζ hζ).range.subtype
  change e (i.baseChange ℂ (r ⊗ₜ[ℚ] x)) = _
  rw [LinearMap.baseChange_tmul]
  change singularCohomologyComplexification (X b p hp) 1 (r ⊗ₜ[ℚ] x.val) = _
  exact singularCohomologyComplexification_tmul _ _ _ _

theorem compactPrimitiveBettiInclusion_conjugate (y : Complexification (P b p hp ζ hζ).range) :
    J b p hp ζ hζ (coefficientConjugation _ y) = conjugateBettiH1 (V b p hp) (J b p hp ζ hζ y) := by
  let C := V b p hp
  let i := (P b p hp ζ hζ).range.subtype
  let e := bettiComplexificationEquiv C 1
  change e (i.baseChange ℂ (coefficientConjugation _ y)) = conjugateBettiH1 C (e (i.baseChange ℂ y))
  rw [baseChange_coefficientConjugation]
  exact complexification_conjugation C (i.baseChange ℂ y)

/-- This is coefficient extension of the rational Poincaré pairing on
the actual compact curve, before any character is selected. -/
theorem compactPrimitiveRationalCup_complexification (x y : Complexification (P b p hp ζ hζ).range) :
    (compactPrimitiveRationalCup b p hp ζ hζ).baseChange ℂ x y =
      compactPeriodComplexPoincareTrace b p hp (singularCohomologyCup (R := ℂ) (X b p hp) 1 1
        (J b p hp ζ hζ x) (J b p hp ζ hζ y)) := by
  let C := V b p hp
  let J := J b p hp ζ hζ
  let B := compactPrimitiveRationalCup b p hp ζ hζ
  let D := compactPeriodComplexPoincareTrace b p hp
  let W := singularCohomologyCup (R := ℂ) (X b p hp) 1 1
  change B.baseChange ℂ x y = D (W (J x) (J y))
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]
  | tmul s u =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul t v =>
      have hJ (a : ℂ) (w : (P b p hp ζ hζ).range) : J (a ⊗ₜ[ℚ] w) = a • C.rationalCohomologyInclusion 1 w.val :=
        compactPrimitiveBettiInclusion_tmul b p hp ζ hζ a w
      let uC : Basic.singularCohomology (ModuleCat.of ℂ ℂ) (X b p hp) 1 := C.rationalCohomologyInclusion 1 u.val
      let vC : Basic.singularCohomology (ModuleCat.of ℂ ℂ) (X b p hp) 1 := C.rationalCohomologyInclusion 1 v.val
      let wQ := singularCohomologyCup (R := ℚ) (X b p hp) 1 1 u.val v.val
      have hCup : W uC vC = C.rationalCohomologyInclusion 2 wQ :=
        (rationalToComplexCohomology_cup (X b p hp) 1 1 u.val v.val).symm
      rw [LinearMap.BilinForm.baseChange_tmul, hJ, hJ]
      change (B u v) • (s * t) = D (W (s • uC) (t • vC))
      have hVec : W (s • uC) = s • W uC := map_smul W _ _
      have hRight : W uC (t • vC) = t • W uC vC := map_smul (W uC) _ _
      rw [hVec, LinearMap.smul_apply, hRight, smul_smul, hCup, map_smul]
      have hD : D (C.rationalCohomologyInclusion 2 wQ) = (B u v : ℂ) :=
        compactPeriodComplexPoincareTrace_rational b p hp _
      rw [hD]
      simp [Algebra.smul_def, mul_comm]

#print axioms compactPeriodComplexPoincareTrace_scale
#print axioms compactPrimitiveRationalCup_complexification

end

end MumfordUpstream.CyclicPeriodCompactCurve
