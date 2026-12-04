import MumfordUpstream.CyclicPeriodPrimitiveCup
import Mathlib.RingTheory.Trace.Basic

/-! Recover the quadratic Hermitian pairing from the rational Poincaré
cup pairing on the actual compact primitive summand. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Module Polynomial Mumford.Cubic Mumford.CyclicPeriodField

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

def primitiveDeckImaginary : (b : CoverType) → PrimitiveDeckField b
  | .gaussian => primitiveDeckRoot .gaussian
  | .eisenstein => 2 * primitiveDeckRoot .eisenstein - 1

def primitiveDeckImaginarySquare : CoverType → ℚ
  | .gaussian => 1
  | .eisenstein => 3

theorem primitiveDeckImaginary_sq (b : CoverType) :
    primitiveDeckImaginary b ^ 2 = -(algebraMap ℚ (PrimitiveDeckField b) (primitiveDeckImaginarySquare b)) := by
  cases b
  · simpa [primitiveDeckImaginary, primitiveDeckImaginarySquare] using gaussian_primitiveDeckRoot_sq
  · simp only [primitiveDeckImaginary, primitiveDeckImaginarySquare, map_ofNat]
    linear_combination 4 * eisenstein_primitiveDeckRoot_sq

theorem primitiveDeckImaginary_conjugation (b : CoverType) :
    primitiveDeckConjugation b (primitiveDeckImaginary b) = -(primitiveDeckImaginary b) := by
  cases b
  · rw [primitiveDeckImaginary, primitiveDeckConjugation_root]
    apply inv_eq_of_mul_eq_one_right
    linear_combination -gaussian_primitiveDeckRoot_sq
  · simp only [primitiveDeckImaginary, map_sub, map_mul, map_ofNat, primitiveDeckConjugation_root, map_one]
    have h : (primitiveDeckRoot .eisenstein)⁻¹ = 1 - primitiveDeckRoot .eisenstein := by
      apply inv_eq_of_mul_eq_one_right
      linear_combination -eisenstein_primitiveDeckRoot_sq
    rw [h]
    ring

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

private abbrev P := compactPeriodRationalPrimitiveProjector b p hp ζ hζ
private abbrev ψ := compactPrimitiveRationalCup b p hp ζ hζ
private abbrev ρ := compactPeriodPrimitiveDeckFieldAction b p hp ζ hζ
private abbrev J := ρ b p hp ζ hζ (primitiveDeckImaginary b)

theorem compactPrimitiveRationalCup_swap (x y : (P b p hp ζ hζ).range) :
    ψ b p hp ζ hζ x y = -ψ b p hp ζ hζ y x := by
  have h := OAI.AlgebraicTopology.Products.CupGradedCommutativity.singularCohomologyCup_graded_comm
    (OAI.AlgebraicGeometry.Betti.Scheme.schemePointSpace (compactPeriodVariety b p hp).toOver)
    (R := ℚ) x.val y.val
  simp only [show (1 : ℕ) * 1 = 1 from rfl, pow_one, neg_smul, one_smul,
    OAI.AlgebraicTopology.Products.CupCohomologyAlgebra.cohomologyCast, LinearMap.id_apply] at h
  unfold ψ compactPrimitiveRationalCup compactPeriodRationalCup
  simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, Submodule.subtype_apply, h, map_neg]

private theorem compactPrimitiveRationalCup_rootAdjoint (x y : (P b p hp ζ hζ).range) :
    ψ b p hp ζ hζ (ρ b p hp ζ hζ (primitiveDeckRoot b) x) y =
      ψ b p hp ζ hζ x (ρ b p hp ζ hζ (primitiveDeckRoot b)⁻¹ y) := by
  let ρ := ρ b p hp ζ hζ
  let r := primitiveDeckRoot b
  let D := compactPeriodPrimitiveDeck b p hp ζ hζ
  have hD : ρ r = D := compactPeriodPrimitiveDeckFieldAction_root b p hp ζ hζ
  have hr := (primitiveDeckRoot_isPrimitiveRoot b).ne_zero b.coverDegree_ne_zero
  have hInv : D (ρ r⁻¹ y) = y := by
    rw [← hD, ← End.mul_apply, ← map_mul, mul_inv_cancel₀ hr, map_one, End.one_apply]
  have h := compactPrimitiveRationalCup_deck b p hp ζ hζ x (ρ r⁻¹ y)
  change ψ b p hp ζ hζ (D x) (D (ρ r⁻¹ y)) = ψ b p hp ζ hζ x (ρ r⁻¹ y) at h
  rw [hInv] at h
  exact congrArg (fun T : End ℚ (P b p hp ζ hζ).range => ψ b p hp ζ hζ (T x) y) hD |>.trans h

/-- The purely imaginary deck generator is skew-adjoint for literal cup. -/
theorem compactPrimitiveRationalCup_imaginarySkew (x y : (P b p hp ζ hζ).range) :
    ψ b p hp ζ hζ (J b p hp ζ hζ x) y = -ψ b p hp ζ hζ x (J b p hp ζ hζ y) := by
  let ρ := ρ b p hp ζ hζ
  let ψ := ψ b p hp ζ hζ
  let r := primitiveDeckRoot b
  have h := compactPrimitiveRationalCup_rootAdjoint b p hp ζ hζ x y
  change ψ (ρ r x) y = ψ x (ρ r⁻¹ y) at h
  cases b with
  | gaussian =>
    have hr : r⁻¹ = -r := by
      apply inv_eq_of_mul_eq_one_right
      linear_combination -gaussian_primitiveDeckRoot_sq
    change ψ (ρ r x) y = -ψ x (ρ r y)
    simpa only [hr, map_neg, LinearMap.neg_apply] using h
  | eisenstein =>
    have hr : r⁻¹ = 1 - r := by
      apply inv_eq_of_mul_eq_one_right
      linear_combination -eisenstein_primitiveDeckRoot_sq
    have hs : ρ (2 * r - 1) = (2 : ℚ) • ρ r - 1 := by
      rw [map_sub, map_mul, map_one, map_ofNat, two_mul, two_smul]
    change ψ (ρ (2 * r - 1) x) y = -ψ x (ρ (2 * r - 1) y)
    rw [hs]
    simp only [hr, map_sub, map_one, LinearMap.sub_apply, End.one_apply,
      LinearMap.smul_apply, map_smul, smul_eq_mul] at h ⊢
    linarith

/-- The literal compact rational Poincaré cup, with its purely imaginary
deck generator, gives the corresponding quadratic Hermitian form. -/
def compactPrimitiveHermitian (x y : (P b p hp ζ hζ).range) : PrimitiveDeckField b :=
  algebraMap ℚ (PrimitiveDeckField b) (ψ b p hp ζ hζ (J b p hp ζ hζ x) y) +
    primitiveDeckImaginary b * algebraMap ℚ (PrimitiveDeckField b) (ψ b p hp ζ hζ x y)

theorem compactPrimitiveHermitian_conjugate_swap (x y : (P b p hp ζ hζ).range) :
    primitiveDeckConjugation b (compactPrimitiveHermitian b p hp ζ hζ y x) =
      compactPrimitiveHermitian b p hp ζ hζ x y := by
  unfold compactPrimitiveHermitian
  simp only [map_add, map_mul, AlgEquiv.commutes, primitiveDeckImaginary_conjugation]
  have h := compactPrimitiveRationalCup_swap b p hp ζ hζ (J b p hp ζ hζ y) x
  have hh := compactPrimitiveRationalCup_imaginarySkew b p hp ζ hζ x y
  rw [h, ← hh, compactPrimitiveRationalCup_swap b p hp ζ hζ y x, map_neg]
  ring

theorem compactPrimitiveHermitian_add_left (x x' y : (P b p hp ζ hζ).range) :
    compactPrimitiveHermitian b p hp ζ hζ (x + x') y =
      compactPrimitiveHermitian b p hp ζ hζ x y + compactPrimitiveHermitian b p hp ζ hζ x' y := by
  simp only [compactPrimitiveHermitian, map_add, LinearMap.add_apply]
  ring

private theorem compactPrimitiveHermitian_rat_smul_left (a : ℚ) (x y : (P b p hp ζ hζ).range) :
    compactPrimitiveHermitian b p hp ζ hζ (a • x) y =
      algebraMap ℚ (PrimitiveDeckField b) a * compactPrimitiveHermitian b p hp ζ hζ x y := by
  simp only [compactPrimitiveHermitian, map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul]
  ring

theorem compactPrimitiveHermitian_imaginary_left (x y : (P b p hp ζ hζ).range) :
    compactPrimitiveHermitian b p hp ζ hζ (J b p hp ζ hζ x) y =
      primitiveDeckImaginary b * compactPrimitiveHermitian b p hp ζ hζ x y := by
  let ρ := ρ b p hp ζ hζ
  let ψ := ψ b p hp ζ hζ
  let θ := primitiveDeckImaginary b
  let d := primitiveDeckImaginarySquare b
  have hJ : ρ θ (ρ θ x) = (-d) • x := by
    rw [← End.mul_apply, ← map_mul, ← pow_two, show θ ^ 2 = -(algebraMap ℚ (PrimitiveDeckField b) d) from primitiveDeckImaginary_sq b,
      ← map_neg, ρ.commutes, Module.algebraMap_end_apply]
  change algebraMap ℚ _ (ψ (ρ θ (ρ θ x)) y) + θ * algebraMap ℚ _ (ψ (ρ θ x) y) =
    θ * (algebraMap ℚ _ (ψ (ρ θ x) y) + θ * algebraMap ℚ _ (ψ x y))
  rw [hJ, map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, map_neg]
  rw [mul_add, ← mul_assoc θ θ, ← pow_two, show θ ^ 2 = -(algebraMap ℚ (PrimitiveDeckField b) d) from primitiveDeckImaginary_sq b]
  ac_rfl

private theorem compactPrimitiveHermitian_root_left (x y : (P b p hp ζ hζ).range) :
    compactPrimitiveHermitian b p hp ζ hζ (ρ b p hp ζ hζ (primitiveDeckRoot b) x) y =
      primitiveDeckRoot b * compactPrimitiveHermitian b p hp ζ hζ x y := by
  cases b with
  | gaussian => exact compactPrimitiveHermitian_imaginary_left .gaussian p hp ζ hζ x y
  | eisenstein =>
    let r := primitiveDeckRoot .eisenstein
    let ρ := ρ .eisenstein p hp ζ hζ
    let θ := primitiveDeckImaginary .eisenstein
    let h := compactPrimitiveHermitian .eisenstein p hp ζ hζ
    have hθ : θ = 2 * r - 1 := rfl
    have hs : ρ θ = (2 : ℚ) • ρ r - 1 := by
      rw [hθ, map_sub, map_mul, map_one, map_ofNat, two_mul, two_smul]
    have hx : ρ r x = (1/2 : ℚ) • (ρ θ x + x) := by
      rw [hs]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply, sub_add_cancel, smul_smul]
      norm_num
    change h (ρ r x) y = r * h x y
    rw [hx]
    dsimp only [h]
    rw [compactPrimitiveHermitian_rat_smul_left, compactPrimitiveHermitian_add_left,
      compactPrimitiveHermitian_imaginary_left]
    rw [show primitiveDeckImaginary .eisenstein = 2 * r - 1 from hθ]
    norm_num
    ring

/-- The form is linear for the actual, original deck field action. -/
theorem compactPrimitiveHermitian_field_left (a : PrimitiveDeckField b) (x y : (P b p hp ζ hζ).range) :
    compactPrimitiveHermitian b p hp ζ hζ (ρ b p hp ζ hζ a x) y =
      a * compactPrimitiveHermitian b p hp ζ hζ x y := by
  let H := compactPrimitiveHermitian b p hp ζ hζ
  let ρ := ρ b p hp ζ hζ
  let r := primitiveDeckRoot b
  have hPow (n : ℕ) : H ((ρ r ^ n) x) y = r ^ n * H x y := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs : H (ρ r ((ρ r ^ n) x)) y = r * H ((ρ r ^ n) x) y :=
        compactPrimitiveHermitian_root_left b p hp ζ hζ ((ρ r ^ n) x) y
      rw [pow_succ', pow_succ', End.mul_apply, hs, ih, mul_assoc]
  obtain ⟨q,rfl⟩ := AdjoinRoot.mk_surjective a
  rw [compactPeriodPrimitiveDeckFieldAction_mk, ← AdjoinRoot.aeval_eq]
  induction q using Polynomial.induction_on' with
  | add q f hq hf =>
    simp only [map_add, LinearMap.add_apply, compactPrimitiveHermitian_add_left, hq, hf, add_mul]
  | monomial n c =>
    change H (aeval (compactPeriodPrimitiveDeck b p hp ζ hζ) (monomial n c) x) y =
      aeval r (monomial n c) * H x y
    rw [← compactPeriodPrimitiveDeckFieldAction_root b p hp ζ hζ]
    change H (aeval (ρ r) (monomial n c) x) y = aeval r (monomial n c) * H x y
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply]
    have hs : H (c • (ρ r ^ n) x) y = algebraMap ℚ (PrimitiveDeckField b) c * H ((ρ r ^ n) x) y :=
      compactPrimitiveHermitian_rat_smul_left b p hp ζ hζ c _ y
    rw [Algebra.smul_def, hs, hPow]

/-- Complex conjugation of the field is the involution in the second argument. -/
theorem compactPrimitiveHermitian_field_right (a : PrimitiveDeckField b) (x y : (P b p hp ζ hζ).range) :
    compactPrimitiveHermitian b p hp ζ hζ x (ρ b p hp ζ hζ a y) =
      primitiveDeckConjugation b a * compactPrimitiveHermitian b p hp ζ hζ x y := by
  rw [← compactPrimitiveHermitian_conjugate_swap b p hp ζ hζ x (ρ b p hp ζ hζ a y),
    compactPrimitiveHermitian_field_left, map_mul, compactPrimitiveHermitian_conjugate_swap]

private theorem primitiveDeck_trace (a : PrimitiveDeckField b) :
    algebraMap ℚ (PrimitiveDeckField b) (Algebra.trace ℚ (PrimitiveDeckField b) a) =
      primitiveDeckConjugation b a + a := by
  classical
  let K := PrimitiveDeckField b
  let g := primitiveDeckConjugation b
  have hg : g ≠ 1 := primitiveDeckConjugation_ne_one b
  have hcard : Fintype.card (K ≃ₐ[ℚ] K) = 2 := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank ℚ K, primitiveDeckField_finrank]
  have huniv : (Finset.univ : Finset (K ≃ₐ[ℚ] K)) = {g, 1} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, hcard, Finset.card_insert_of_notMem, Finset.card_singleton]
    simpa using hg
  rw [trace_eq_sum_automorphisms, huniv, Finset.sum_insert (by simpa using hg), Finset.sum_singleton]
  rfl

/-- Tracing the Hermitian form, with the displayed imaginary coefficient,
recovers Poincaré evaluation of the original rational cup exactly. -/
theorem compactPrimitiveHermitian_trace (x y : (P b p hp ζ hζ).range) :
    Algebra.trace ℚ (PrimitiveDeckField b)
      (compactPrimitiveHermitian b p hp ζ hζ x y / (2 * primitiveDeckImaginary b)) =
      compactPrimitiveRationalCup b p hp ζ hζ x y := by
  let θ := primitiveDeckImaginary b
  have hn : θ ≠ 0 := by
    have hs := primitiveDeckImaginary_sq b
    cases b <;> intro hz <;> change primitiveDeckImaginary _ = 0 at hz <;>
      rw [hz] at hs <;> norm_num [primitiveDeckImaginarySquare] at hs
  apply (algebraMap ℚ (PrimitiveDeckField b)).injective
  rw [primitiveDeck_trace]
  simp only [compactPrimitiveHermitian, map_div₀, map_mul, map_add, map_ofNat, AlgEquiv.commutes,
    primitiveDeckImaginary_conjugation]
  change (_ + -θ * _) / (2 * -θ) + (_ + θ * _) / (2 * θ) = _
  field_simp
  ring

#print axioms compactPrimitiveRationalCup_imaginarySkew
#print axioms compactPrimitiveHermitian_conjugate_swap
#print axioms compactPrimitiveHermitian_imaginary_left
#print axioms compactPrimitiveHermitian_field_left
#print axioms compactPrimitiveHermitian_field_right
#print axioms compactPrimitiveHermitian_trace

end

end MumfordUpstream.CyclicPeriodCompactCurve
