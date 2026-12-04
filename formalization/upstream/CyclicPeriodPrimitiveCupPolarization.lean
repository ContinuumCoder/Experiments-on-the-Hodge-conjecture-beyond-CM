import MumfordUpstream.CyclicPeriodRationalCupComplexification

/-! The native primitive rational Poincaré form is a polarization after
the rational orientation sign dictated by the complex comparison. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Module Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.PolarizationFromPositiveForm.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.TopCup.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.KahlerTopTrace.CM.Construction
open OAI.AlgebraicTopology.Products.CupCohomology
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem baseChange_rational_scalar {U : Type*} [AddCommGroup U] [Module ℚ U]
    (c : ℚ) (B : LinearMap.BilinForm ℚ U) (x y : Complexification U) :
    (c • B).baseChange ℂ x y = (c : ℂ) * B.baseChange ℂ x y := by
  induction x using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv, mul_add]
  | tmul z u =>
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb, mul_add]
    | tmul w v =>
      simp [LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def]
      ring

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

private abbrev V := compactPeriodVariety b p hp
private abbrev H := compactPeriodPrimitiveHodgeStructure b p hp ζ hζ
private abbrev J := compactPrimitiveBettiInclusion b p hp ζ hζ
private abbrev B := compactPrimitiveRationalCup b p hp ζ hζ

/-- The primitive polarization has the exact Poincaré cup form, up to a
single rational sign. The orientation is chosen from the actual Hodge types. -/
theorem exists_orientedCompactPrimitiveCupPolarization :
    ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧
      ∃ Q : CM.Polarization.WeightOnePolarization (H b p hp ζ hζ), Q.form = ε • B b p hp ζ hζ := by
  let C := V b p hp
  let H := H b p hp ζ hζ
  let J := J b p hp ζ hζ
  let B := B b p hp ζ hζ
  obtain ⟨r,hr,ht⟩ := compactPeriodComplexPoincareTrace_scale b p hp
  have hε : ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧ 0 < (ε : ℝ) * r := by
    rcases lt_or_gt_of_ne hr with hn | hp₀
    · exact ⟨-1, Or.inr rfl, by simpa using (neg_pos.mpr hn)⟩
    · exact ⟨1, Or.inl rfl, by simpa using hp₀⟩
  obtain ⟨ε,hε,hs⟩ := hε
  have hType (x) (hx : x ∈ H.holomorphic) : J x ∈ C.pureBettiSubspace 1 0 :=
    compactPeriodPrimitiveHodgeInclusion b p hp ζ hζ x hx
  refine ⟨ε,hε,weightOnePolarizationOfPositive H (ε • B) ?_ ?_ ?_,rfl⟩
  · intro x
    have h := compactPrimitiveRationalCup_swap b p hp ζ hζ x x
    change B x x = -B x x at h
    have hAlt : B x x = 0 := by linarith
    simp [hAlt]
  · intro x hx y hy
    have hdim : 0 + 1 = finrank ℂ C.analyticModel := by
      rw [C.analyticModel_complex_finrank, show C.complexDimension = 1 from compactPeriod_complexDimension b p hp]
    have hX : B.baseChange ℂ x y = compactPeriodComplexPoincareTrace b p hp
        (singularCohomologyCup (R := ℂ) (schemePointSpace C.toOver) 1 1 (J x) (J y)) :=
      compactPrimitiveRationalCup_complexification b p hp ζ hζ x y
    rw [baseChange_rational_scalar, hX, ht, ← complexH1TopCup_at_zero C,
      complexH1TopCup_holomorphic_zero C 0 hdim _ _ (hType x hx) (hType y hy), map_zero, mul_zero, mul_zero]
  · intro x hx hne
    have hX : J x ≠ 0 := fun h => hne ((compactPrimitiveBettiInclusion_injective b p hp ζ hζ)
      (h.trans (map_zero J).symm))
    have hpos := compactPeriodCupForm_positive b p hp (J x) (hType x hx) hX
    have hCup : B.baseChange ℂ x (coefficientConjugation _ x) = compactPeriodComplexPoincareTrace b p hp
        (singularCohomologyCup (R := ℂ) (schemePointSpace C.toOver) 1 1 (J x) (J (coefficientConjugation _ x))) :=
      compactPrimitiveRationalCup_complexification b p hp ζ hζ x (coefficientConjugation _ x)
    have hJ := compactPrimitiveBettiInclusion_conjugate b p hp ζ hζ x
    change J (coefficientConjugation _ x) = _ at hJ
    rw [baseChange_rational_scalar, hCup, hJ, ht, ← complexH1TopCup_at_zero C]
    have hE : (ε : ℂ) = ((ε : ℝ) : ℂ) := by norm_cast
    rw [hE]
    let w := fubiniStudyTopTrace C 0 (complexH1TopCup C 0 (J x)
      (HodgeComparison.BettiConjugation.CM.Construction.conjugateBettiH1 C (J x)))
    change 0 < (Complex.I * (((ε : ℝ) : ℂ) * ((r : ℂ) * w))).re
    have hCmp : Complex.I * (((ε : ℝ) : ℂ) * ((r : ℂ) * w)) = ((((ε : ℝ) * r : ℝ) : ℂ) * (Complex.I * w)) := by
      push_cast
      ring
    rw [hCmp]
    change 0 < (((((ε : ℝ) * r : ℝ) : ℂ)) * compactPeriodCupForm b p hp (J x) (J x)).re
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos hs hpos

#print axioms exists_orientedCompactPrimitiveCupPolarization

end

end MumfordUpstream.CyclicPeriodCompactCurve
