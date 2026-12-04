import Mumford.EvenCoverCharacters
import Mumford.CubicPlaneConfiguration

/-! The branch-free change of coordinates in the cubic part of the
even-degree cyclic-cover construction. This includes the sextic case. -/

namespace Mumford.EvenCoverCharacters

open Mumford.CubicDivisorTransition Mumford.CubicPlaneConfiguration

noncomputable section

variable {k : Type*} [Field k]

/-- The twist of the hyperelliptic fibre after taking the diagonal deck quotient. -/
def hyperellipticTwist (m : ℕ) (A x : k) : k :=
  x ^ hyperellipticExponent m + if m % 2 = 1 then A else A * x

theorem hyperellipticTwist_scale (m : ℕ) (δ A x : k) :
    hyperellipticTwist m (δ ^ (2 * m) * A) (δ ^ 2 * x) =
      δ ^ (2 * hyperellipticExponent m) * hyperellipticTwist m A x := by
  by_cases h : m % 2 = 1
  · simp only [hyperellipticTwist, hyperellipticExponent, ite_eq_left h, mul_pow, ← pow_mul, mul_add]
  · simp only [hyperellipticTwist, hyperellipticExponent, ite_eq_right h, mul_pow, ← pow_mul, mul_add]
    rw [Nat.mul_one, pow_add δ]
    ring

def hyperellipticQuotientCoordinates (m : ℕ) (ξ x y : k) : k × k :=
  (ξ ^ 2 * x, ξ ^ hyperellipticExponent m * y)

/-- With a chosen root of the nonzero branch coefficient, the invariant
coordinates and their inverse identify the two affine fibres. -/
def hyperellipticQuotientFibreEquiv (m : ℕ) (ξ : k) (hξ : ξ ≠ 0) :
    {xy : k × k // xy.2 ^ 2 = hyperellipticTwist m 1 xy.1} ≃
      {XY : k × k // XY.2 ^ 2 = hyperellipticTwist m (ξ ^ (2 * m)) XY.1} := by
  let u := ξ ^ 2
  let v := ξ ^ hyperellipticExponent m
  have hu : u ≠ 0 := pow_ne_zero _ hξ
  have hv : v ≠ 0 := pow_ne_zero _ hξ
  have he (x y : k) : (v * y) ^ 2 = hyperellipticTwist m (ξ ^ (2 * m)) (u * x) ↔
      y ^ 2 = hyperellipticTwist m 1 x := by
    dsimp only [u, v]
    rw [show ξ ^ (2 * m) = ξ ^ (2 * m) * 1 by rw [mul_one], hyperellipticTwist_scale,
      mul_pow, ← pow_mul, Nat.mul_comm (hyperellipticExponent m) 2, mul_right_inj' (pow_ne_zero _ hξ)]
  have hcancel (a b : k) (hb : b ≠ 0) : b * (a / b) = a := by rw [mul_comm, div_mul_cancel₀ _ hb]
  refine ⟨fun p => ⟨hyperellipticQuotientCoordinates m ξ p.val.1 p.val.2, (he _ _).mpr p.property⟩,
    fun p => ⟨(p.val.1 / u, p.val.2 / v), (he _ _).mp ?_⟩, ?_, ?_⟩
  · simpa only [hcancel _ _ hu, hcancel _ _ hv] using p.property
  · intro p
    apply Subtype.ext
    exact Prod.ext (mul_div_cancel_left₀ _ hu) (mul_div_cancel_left₀ _ hv)
  · intro p
    apply Subtype.ext
    exact Prod.ext (hcancel _ _ hu) (hcancel _ _ hv)

/-- Equality in the invariant coordinates is exactly the diagonal
root-of-unity relation on lifts above a nonzero branch coefficient. -/
theorem hyperellipticQuotientCoordinates_eq_iff (m : ℕ) (ξ₀ ξ₁ x₀ x₁ y₀ y₁ : k)
    (hξ₀ : ξ₀ ≠ 0) (hpow : ξ₀ ^ (2 * m) = ξ₁ ^ (2 * m)) :
    hyperellipticQuotientCoordinates m ξ₀ x₀ y₀ = hyperellipticQuotientCoordinates m ξ₁ x₁ y₁ ↔
      ∃ ζ : k, ζ ^ (2 * m) = 1 ∧ ξ₁ = ζ * ξ₀ ∧ x₀ = ζ ^ 2 * x₁ ∧
        y₀ = ζ ^ hyperellipticExponent m * y₁ := by
  constructor
  · intro he
    let ζ := ξ₁ / ξ₀
    have hξ : ξ₁ = ζ * ξ₀ := (div_mul_cancel₀ _ hξ₀).symm
    have hζ : ζ ^ (2 * m) = 1 := by
      apply mul_right_cancel₀ (pow_ne_zero (2 * m) hξ₀)
      rw [← mul_pow, ← hξ, one_mul, hpow]
    have move (s : ℕ) (a b : k) (h : ξ₀ ^ s * a = ξ₁ ^ s * b) : a = ζ ^ s * b := by
      apply mul_left_cancel₀ (pow_ne_zero s hξ₀)
      rw [h, show ξ₁ ^ s = ζ ^ s * ξ₀ ^ s by rw [hξ, mul_pow]]
      ring
    exact ⟨ζ, hζ, hξ, move 2 _ _ (congrArg Prod.fst he),
      move (hyperellipticExponent m) _ _ (congrArg Prod.snd he)⟩
  · rintro ⟨ζ, _, hξ, hx, hy⟩
    apply Prod.ext
    · change ξ₀ ^ 2 * x₀ = ξ₁ ^ 2 * x₁
      rw [hξ, hx, mul_pow]
      ring
    · change ξ₀ ^ hyperellipticExponent m * y₀ = ξ₁ ^ hyperellipticExponent m * y₁
      rw [hξ, hy, mul_pow]
      ring

/-- On the affine `s` chart, the first and second blocks contribute
`S(s-1)` and `Rs`. The coordinate substitution extracts a full `2m`th power. -/
theorem cubeBranchCoefficient (m : ℕ) (hm : 2 ≤ m) (S R s : k) :
    (S * (s - 1)) ^ (m - 1) * (R * s) * (s ^ (2 * m - 1) * (s - 1) ^ (m + 1)) =
      (s * (s - 1)) ^ (2 * m) * (S ^ (m - 1) * R) := by
  rw [mul_pow, mul_pow]
  have h₁ : s ^ (2 * m) = s * s ^ (2 * m - 1) := by
    rw [← pow_succ', show 2 * m - 1 + 1 = 2 * m by omega]
  have h₂ : (s - 1) ^ (2 * m) = (s - 1) ^ (m - 1) * (s - 1) ^ (m + 1) := by
    rw [← pow_add, show m - 1 + (m + 1) = 2 * m by omega]
  rw [h₁, h₂]
  ring

def fixedCubicRight (m : ℕ) (c S R : k) : k :=
  if m % 2 = 1 then c ^ m * S + R else c * (c ^ m * S + R)

def quarticPencilRight (m : ℕ) (c P Q s : k) : k :=
  (if m % 2 = 1 then 1 else c) * (s * (s - 1) * (c ^ m * P * s + Q * (s - 1)))

/-- The older branch coordinates exhibit the same fixed-parameter fibre
as the quartic double-cover pencil, including the scalar in even parity. -/
theorem fixedCubicRight_to_quarticPencil (m : ℕ) (c P Q s : k)
    (hs : s ≠ 0) (hs₁ : s ≠ 1) :
    (s * (s - 1)) ^ 2 * fixedCubicRight m c (P / (s - 1)) (Q / s) =
      quarticPencilRight m c P Q s := by
  have hd : s - 1 ≠ 0 := sub_ne_zero.mpr hs₁
  by_cases h : m % 2 = 1 <;>
    simp only [fixedCubicRight, quarticPencilRight, h, ↓reduceIte, one_mul] <;>
    field_simp <;> ring

def fixedParameterPencilEquiv (m : ℕ) (c P Q s : k) (hs : s ≠ 0) (hs₁ : s ≠ 1) :
    {n : k // n ^ 2 = fixedCubicRight m c (P / (s - 1)) (Q / s)} ≃
      {w : k // w ^ 2 = quarticPencilRight m c P Q s} := by
  let δ := s * (s - 1)
  have hδ : δ ≠ 0 := mul_ne_zero hs (sub_ne_zero.mpr hs₁)
  have he (n : k) : (δ * n) ^ 2 = quarticPencilRight m c P Q s ↔
      n ^ 2 = fixedCubicRight m c (P / (s - 1)) (Q / s) := by
    rw [mul_pow, ← fixedCubicRight_to_quarticPencil m c P Q s hs hs₁]
    change δ ^ 2 * n ^ 2 = δ ^ 2 * _ ↔ _
    rw [mul_right_inj' (pow_ne_zero _ hδ)]
  refine ⟨fun n => ⟨δ * n.val, (he _).mpr n.property⟩,
    fun w => ⟨w.val / δ, (he _).mp ?_⟩, ?_, ?_⟩
  · rw [mul_comm δ, div_mul_cancel₀ _ hδ]
    exact w.property
  · intro n
    exact Subtype.ext (mul_div_cancel_left₀ _ hδ)
  · intro w
    apply Subtype.ext
    change δ * (w.val / δ) = w.val
    rw [mul_comm δ, div_mul_cancel₀ _ hδ]

theorem hyperellipticTwist_fixedParameter (m : ℕ) (hm : 2 ≤ m) (c S R : k) :
    hyperellipticTwist m (S ^ (m - 1) * R) (c * S) =
      (S ^ (m / 2)) ^ 2 * fixedCubicRight m c S R := by
  by_cases h : m % 2 = 1
  · have hs : m - 1 = m / 2 * 2 := by omega
    have hS : S ^ m = S ^ (m - 1) * S := by rw [← pow_succ, show m - 1 + 1 = m by omega]
    rw [hyperellipticTwist, hyperellipticExponent, fixedCubicRight, ite_eq_left h, ite_eq_left h, ite_eq_left h,
      mul_pow, hS, ← pow_mul, ← hs]
    ring
  · have hs : m = m / 2 * 2 := by omega
    have hS : S ^ (m + 1) = S ^ m * S := pow_succ S m
    have hR : S ^ (m - 1) * S = S ^ m := by rw [← pow_succ, show m - 1 + 1 = m by omega]
    rw [hyperellipticTwist, hyperellipticExponent, fixedCubicRight, ite_eq_right h, ite_eq_right h, ite_eq_right h,
      mul_pow, pow_succ c m, hS, ← pow_mul, ← hs]
    calc
      _ = (c ^ m * c) * (S ^ m * S) + (S ^ (m - 1) * S) * (R * c) := by ring
      _ = _ := by rw [hR]; ring

/-- The extracted coordinate change and its inverse are exact on the
branch-free open. The two sides use the ordinary affine equations. -/
def fixedParameterCubeEquiv (m : ℕ) (hm : 2 ≤ m) (S R s : k)
    (hS : S ≠ 0) (hs : s ≠ 0) (hs₁ : s ≠ 1) :
    {cN : k × k // cN.2 ^ 2 = fixedCubicRight m cN.1 S R} ≃
      {XY : k × k // XY.2 ^ 2 = hyperellipticTwist m
        ((S * (s - 1)) ^ (m - 1) * (R * s) * (s ^ (2 * m - 1) * (s - 1) ^ (m + 1))) XY.1} := by
  let δ := s * (s - 1)
  have hδ : δ ≠ 0 := mul_ne_zero hs (sub_ne_zero.mpr hs₁)
  let u := δ ^ 2 * S
  let v := δ ^ hyperellipticExponent m * S ^ (m / 2)
  have hu : u ≠ 0 := mul_ne_zero (pow_ne_zero _ hδ) hS
  have hv : v ≠ 0 := mul_ne_zero (pow_ne_zero _ hδ) (pow_ne_zero _ hS)
  have he (c : k) : hyperellipticTwist m
      ((S * (s - 1)) ^ (m - 1) * (R * s) * (s ^ (2 * m - 1) * (s - 1) ^ (m + 1))) (u * c) =
      v ^ 2 * fixedCubicRight m c S R := by
    rw [cubeBranchCoefficient m hm, show (s * (s - 1)) = δ from rfl,
      show u * c = δ ^ 2 * (c * S) by dsimp [u]; ring, hyperellipticTwist_scale,
      hyperellipticTwist_fixedParameter m hm]
    have hvpow : v ^ 2 = δ ^ (2 * hyperellipticExponent m) * (S ^ (m / 2)) ^ 2 := by
      change (δ ^ hyperellipticExponent m * S ^ (m / 2)) ^ 2 = _
      rw [mul_pow, ← pow_mul, Nat.mul_comm (hyperellipticExponent m) 2]
    rw [hvpow, mul_assoc]
  have hChange (c n : k) : (v * n) ^ 2 = hyperellipticTwist m
      ((S * (s - 1)) ^ (m - 1) * (R * s) * (s ^ (2 * m - 1) * (s - 1) ^ (m + 1))) (u * c) ↔
      n ^ 2 = fixedCubicRight m c S R := by
    rw [he, mul_pow, mul_right_inj' (pow_ne_zero 2 hv)]
  have hcancel (a b : k) (hb : b ≠ 0) : b * (a / b) = a := by
    rw [mul_comm, div_mul_cancel₀ _ hb]
  refine ⟨fun p => ⟨(u * p.val.1, v * p.val.2), (hChange _ _).mpr p.property⟩,
    fun p => ⟨(p.val.1 / u, p.val.2 / v), (hChange _ _).mp ?_⟩, ?_, ?_⟩
  · simpa only [hcancel _ _ hu, hcancel _ _ hv] using p.property
  · intro p
    apply Subtype.ext
    exact Prod.ext (mul_div_cancel_left₀ _ hu) (mul_div_cancel_left₀ _ hv)
  · intro p
    apply Subtype.ext
    exact Prod.ext (hcancel _ _ hu) (hcancel _ _ hv)

/-- In the cubic affine chart with `e = 1`, the two residual products
are precisely the two groups of incidence factors in the compact equation. -/
theorem fixedCubicRight_eq_finiteEquation (m : ℕ) (P : PlaneRows k) (c h b f x n z : k)
    (hz : n ^ 2 = if m % 2 = 1 then z ^ 2 else c * z ^ 2)
    (hc : c ≠ 0) :
    let A := coefficients P (c ^ m)
    let S := h * b * finiteLinear A.u h 1 b f x * finiteLinear A.v h 1 b f x
    let R := (A.a5 + A.a5Base * h) * finiteLinear A.a6 h 1 b f x *
      finiteLinear A.j7 h 1 b f x * finiteLinear A.j8 h 1 b f x
    (n ^ 2 = fixedCubicRight m c S R) ↔ finiteEquation A h 1 b f x z = 0 := by
  dsimp only
  rw [fixedCubicRight, hz]
  have he : finiteEquation (coefficients P (c ^ m)) h 1 b f x z =
      z ^ 2 - (c ^ m * (h * b * finiteLinear (coefficients P (c ^ m)).u h 1 b f x *
        finiteLinear (coefficients P (c ^ m)).v h 1 b f x) +
        ((coefficients P (c ^ m)).a5 + (coefficients P (c ^ m)).a5Base * h) *
          finiteLinear (coefficients P (c ^ m)).a6 h 1 b f x *
          finiteLinear (coefficients P (c ^ m)).j7 h 1 b f x * finiteLinear (coefficients P (c ^ m)).j8 h 1 b f x) := by
    simp only [finiteEquation, one_mul, coefficients]
    ring
  rw [he, sub_eq_zero]
  by_cases hp : m % 2 = 1 <;> simp [hp, hc]

#print axioms cubeBranchCoefficient
#print axioms hyperellipticQuotientFibreEquiv
#print axioms hyperellipticQuotientCoordinates_eq_iff
#print axioms fixedParameterCubeEquiv
#print axioms fixedParameterPencilEquiv
#print axioms fixedCubicRight_eq_finiteEquation

end

end Mumford.EvenCoverCharacters
