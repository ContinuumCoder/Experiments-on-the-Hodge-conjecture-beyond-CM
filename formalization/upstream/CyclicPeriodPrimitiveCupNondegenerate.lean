import MumfordUpstream.CyclicPeriodPrimitiveHermitian
import OAI.AlgebraicTopology.Cohomology.Singular.UniversalCoefficient

/-! Nondegeneracy of the compact primitive pairing, obtained by an actual
self-adjoint projector in the Poincaré pairing of the compact curve. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Module Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev V := compactPeriodVariety b p hp
private abbrev Q := compactPeriodRationalCup b p hp
private abbrev U := (V b p hp).rationalCohomology 1

theorem compactPeriodRationalCup_right_nondegenerate (x : U b p hp)
    (hx : ∀ y : U b p hp, Q b p hp y x = 0) : x = 0 := by
  let C := V b p hp
  have hd : 1 + 1 = 2 * C.complexDimension := by rw [show C.complexDimension = 1 from compactPeriod_complexDimension b p hp]
  let e := UniversalCoefficient.singularUniversalCoefficientEquiv (F := ℚ) (schemePointSpace C.toOver) 1
  apply e.injective
  rw [map_zero]
  apply LinearMap.ext
  intro z
  obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso (C.poincareDuality 1 1 hd).hom).surjective z
  change Mumford.Betti.pairing C 1 1 hd y x = 0
  simpa only [Q, compactPeriodRationalCup_eq_pairing, Mumford.Betti.pairingLinear_apply] using hx y

variable (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

private abbrev T := compactPeriodRationalDeck b p hp ζ hζ
private abbrev P := compactPeriodRationalPrimitiveProjector b p hp ζ hζ

private theorem compactPeriodRationalCup_power (n : ℕ) (x y : U b p hp) :
    Q b p hp ((T b p hp ζ hζ ^ n) x) ((T b p hp ζ hζ ^ n) y) = Q b p hp x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', End.mul_apply, End.mul_apply, compactPeriodRationalCup_deck, ih]

private theorem compactPeriodRationalCup_complementary_powers (n m : ℕ) (hm : n + m = b.coverDegree)
    (x y : U b p hp) :
    Q b p hp ((T b p hp ζ hζ ^ n) x) y = Q b p hp x ((T b p hp ζ hζ ^ m) y) := by
  have h : (T b p hp ζ hζ ^ n) * (T b p hp ζ hζ ^ m) = 1 := by
    rw [← pow_add, hm, compactPeriodRationalDeck_pow]
  have hQ := compactPeriodRationalCup_power b p hp ζ hζ n x ((T b p hp ζ hζ ^ m) y)
  rwa [← End.mul_apply, h, End.one_apply] at hQ

/-- Each coefficient of the primitive projector agrees with its inverse
deck coefficient, making the original rational projector cup self-adjoint. -/
theorem compactPeriodRationalPrimitiveProjector_cup_adjoint (x y : U b p hp) :
    Q b p hp (P b p hp ζ hζ x) y = Q b p hp x (P b p hp ζ hζ y) := by
  let T := T b p hp ζ hζ
  let Q := Q b p hp
  have hFlip := compactPeriodRationalCup_complementary_powers b p hp ζ hζ
  change Q (aeval T (primitiveDeckProjectorPolynomial b) x) y = Q x (aeval T (primitiveDeckProjectorPolynomial b) y)
  cases b with
  | gaussian =>
    have h₂ := hFlip 2 2 rfl x y
    simp only [primitiveDeckProjectorPolynomial, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, map_sub, map_one, map_pow, aeval_X, LinearMap.smul_apply,
      LinearMap.sub_apply, End.one_apply, map_smul, smul_eq_mul] at h₂ ⊢
    linarith
  | eisenstein =>
    have h₁ := hFlip 1 5 rfl x y
    have h₂ := hFlip 2 4 rfl x y
    have h₃ := hFlip 3 3 rfl x y
    have h₄ := hFlip 4 2 rfl x y
    have h₅ := hFlip 5 1 rfl x y
    simp only [primitiveDeckProjectorPolynomial, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, map_add, map_sub, map_pow, aeval_X, map_ofNat,
      two_mul, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      End.ofNat_apply, two_nsmul, map_smul, smul_eq_mul, pow_one] at h₁ h₂ h₃ h₄ h₅ ⊢
    linarith

theorem compactPrimitiveRationalCup_right_nondegenerate (x : (P b p hp ζ hζ).range)
    (hx : ∀ y, compactPrimitiveRationalCup b p hp ζ hζ y x = 0) : x = 0 := by
  apply Subtype.ext
  apply compactPeriodRationalCup_right_nondegenerate b p hp
  let P := P b p hp ζ hζ
  have hFix : P x.val = x.val := by
    obtain ⟨u,hu⟩ := x.property
    rw [← hu]
    exact LinearMap.congr_fun (compactPeriodRationalPrimitiveProjector_idempotent b p hp ζ hζ) u
  intro y
  have h := hx ⟨P y,⟨y,rfl⟩⟩
  change Q b p hp (P y) x.val = 0 at h
  rw [compactPeriodRationalPrimitiveProjector_cup_adjoint b p hp ζ hζ, hFix] at h
  exact h

/-- The exact trace identity transfers nondegeneracy from rational cup
to the compact primitive Hermitian form. -/
theorem compactPrimitiveHermitian_right_nondegenerate (x : (P b p hp ζ hζ).range)
    (hx : ∀ y, compactPrimitiveHermitian b p hp ζ hζ y x = 0) : x = 0 := by
  apply compactPrimitiveRationalCup_right_nondegenerate b p hp ζ hζ x
  intro y
  rw [← compactPrimitiveHermitian_trace, hx, zero_div, map_zero]

#print axioms compactPeriodRationalPrimitiveProjector_cup_adjoint
#print axioms compactPrimitiveRationalCup_right_nondegenerate
#print axioms compactPrimitiveHermitian_right_nondegenerate

end

end MumfordUpstream.CyclicPeriodCompactCurve
