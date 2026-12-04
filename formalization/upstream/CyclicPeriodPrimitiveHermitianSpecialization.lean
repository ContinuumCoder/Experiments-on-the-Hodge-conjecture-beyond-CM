import MumfordUpstream.CyclicPeriodRationalCupComplexification

/-! At the selected complex embedding, the intrinsic rational Hermitian
form agrees with the analytic compact cup pairing up to orientation and scale. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Module Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexMultiplication.WeightOne.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.KahlerTopTrace.CM.Construction
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.BettiConjugation.CM.Construction
open OAI.AlgebraicTopology.Products.CupCohomology
open scoped TensorProduct

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

private abbrev V := compactPeriodVariety b p hp
private abbrev P := compactPeriodRationalPrimitiveProjector b p hp ζ hζ
private abbrev J := compactPrimitiveBettiInclusion b p hp ζ hζ
private abbrev D := compactPeriodPrimitiveDeckFieldAction b p hp ζ hζ (primitiveDeckImaginary b)
private abbrev B := (compactPrimitiveRationalCup b p hp ζ hζ).baseChange ℂ

/-- The embedded Hermitian form on the complexified rational primitive
space. The conjugation is the canonical one of rational Betti cohomology. -/
def compactPrimitiveHermitianAtEmbedding (σ : PrimitiveDeckField b →ₐ[ℚ] ℂ)
    (x y : Complexification (P b p hp ζ hζ).range) : ℂ :=
  B b p hp ζ hζ ((D b p hp ζ hζ).baseChange ℂ x) (coefficientConjugation _ y) +
    σ (primitiveDeckImaginary b) * B b p hp ζ hζ x (coefficientConjugation _ y)

theorem compactPrimitiveHermitianAtEmbedding_rational (σ : PrimitiveDeckField b →ₐ[ℚ] ℂ)
    (x y : (P b p hp ζ hζ).range) :
    compactPrimitiveHermitianAtEmbedding b p hp ζ hζ σ ((1 : ℂ) ⊗ₜ[ℚ] x) ((1 : ℂ) ⊗ₜ[ℚ] y) =
      σ (compactPrimitiveHermitian b p hp ζ hζ x y) := by
  simp only [compactPrimitiveHermitianAtEmbedding, coefficientConjugation_tmul, star_one,
    LinearMap.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul,
    compactPrimitiveHermitian, map_add, map_mul, AlgHom.commutes, Algebra.smul_def, mul_one]

private theorem primitiveDeckImaginary_embedding (z : ℂ) (hz : IsPrimitiveRoot z b.coverDegree) :
    let σ := primitiveDeckFieldEmbedding b z hz
    σ (primitiveDeckImaginary b) = ((σ (primitiveDeckImaginary b)).im : ℂ) * Complex.I ∧
    (σ (primitiveDeckImaginary b)).im ≠ 0 := by
  let σ := primitiveDeckFieldEmbedding b z hz
  let θ := primitiveDeckImaginary b
  have hConj := primitiveDeckEmbedding_conjugation b hz θ
  rw [show primitiveDeckConjugation b θ = -θ from primitiveDeckImaginary_conjugation b, map_neg] at hConj
  have hRe : (σ θ).re = 0 := by
    have h := congrArg Complex.re hConj
    change (-σ θ).re = (star (σ θ)).re at h
    rw [Complex.neg_re, show (star (σ θ)).re = (σ θ).re from Complex.conj_re _] at h
    linarith
  have hEq : σ θ = ((σ θ).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hRe, Complex.mul_re, Complex.mul_im]
  refine ⟨hEq,?_⟩
  intro hz₀
  have hZero : σ θ = 0 := by rw [hEq,hz₀,Complex.ofReal_zero,zero_mul]
  have hθ : θ = 0 := σ.injective (hZero.trans (map_zero _).symm)
  have hs := primitiveDeckImaginary_sq b
  change θ ^ 2 = _ at hs
  rw [hθ] at hs
  cases b <;> norm_num [primitiveDeckImaginarySquare] at hs

/-- On the chosen primitive character, the intrinsic rational Hermitian
form is a nonzero real multiple of the actual compact cup pairing. -/
theorem compactPrimitiveHermitianAtEmbedding_cup (z : ℂ) (hz : IsPrimitiveRoot z b.coverDegree) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ (x y : Complexification (P b p hp ζ hζ).range),
      J b p hp ζ hζ x ∈ compactPeriodDeckEigenspace b p hp ζ hζ z →
      compactPrimitiveHermitianAtEmbedding b p hp ζ hζ (primitiveDeckFieldEmbedding b z hz) x y =
        (c : ℂ) * compactPeriodCupForm b p hp (J b p hp ζ hζ x) (J b p hp ζ hζ y) := by
  let σ := primitiveDeckFieldEmbedding b z hz
  let θ := primitiveDeckImaginary b
  let d := (σ θ).im
  let J := J b p hp ζ hζ
  let B := B b p hp ζ hζ
  obtain ⟨c,hc,hTrace⟩ := compactPeriodComplexPoincareTrace_scale b p hp
  obtain ⟨hθ,hd⟩ := primitiveDeckImaginary_embedding b z hz
  change σ θ = (d : ℂ) * Complex.I at hθ
  change d ≠ 0 at hd
  refine ⟨2 * c * d, mul_ne_zero (mul_ne_zero two_ne_zero hc) hd, ?_⟩
  intro x y hx
  have hD : (D b p hp ζ hζ).baseChange ℂ x = σ θ • x :=
    compactPeriodPrimitiveDeckFieldAction_character b p hp ζ hζ hz θ x hx
  let ybar := coefficientConjugation _ y
  have hB : B x ybar = compactPeriodComplexPoincareTrace b p hp
    (singularCohomologyCup (R := ℂ) (schemePointSpace (V b p hp).toOver) 1 1
      (J x) (J ybar)) := compactPrimitiveRationalCup_complexification b p hp ζ hζ x ybar
  have hJ : J ybar = conjugateBettiH1 (V b p hp) (J y) := compactPrimitiveBettiInclusion_conjugate b p hp ζ hζ y
  have hS : B (σ θ • x) ybar = σ θ * B x ybar := by rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
  change B ((D b p hp ζ hζ).baseChange ℂ x) ybar + σ θ * B x ybar = _
  rw [hD, hS, hB, hJ, hTrace, hθ]
  unfold compactPeriodCupForm
  rw [complexH1TopCup_at_zero]
  push_cast
  ring

/-- A rational orientation sign gives the positive normalization on the
same compact character that is used for the period chart. -/
theorem compactPrimitiveHermitianAtEmbedding_positive_cup (z : ℂ) (hz : IsPrimitiveRoot z b.coverDegree) :
    ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (x y : Complexification (P b p hp ζ hζ).range),
        J b p hp ζ hζ x ∈ compactPeriodDeckEigenspace b p hp ζ hζ z →
        (ε : ℂ) * compactPrimitiveHermitianAtEmbedding b p hp ζ hζ (primitiveDeckFieldEmbedding b z hz) x y =
          (c : ℂ) * compactPeriodCupForm b p hp (J b p hp ζ hζ x) (J b p hp ζ hζ y) := by
  obtain ⟨c,hc,h⟩ := compactPrimitiveHermitianAtEmbedding_cup b p hp ζ hζ z hz
  rcases lt_or_gt_of_ne hc with hn | hp₀
  · refine ⟨-1, Or.inr rfl, -c, neg_pos.mpr hn, ?_⟩
    intro x y hx
    rw [h x y hx]
    push_cast
    ring
  · refine ⟨1, Or.inl rfl, c, hp₀, ?_⟩
    intro x y hx
    simpa using h x y hx

#print axioms compactPrimitiveHermitianAtEmbedding_rational
#print axioms compactPrimitiveHermitianAtEmbedding_positive_cup

end

end MumfordUpstream.CyclicPeriodCompactCurve
