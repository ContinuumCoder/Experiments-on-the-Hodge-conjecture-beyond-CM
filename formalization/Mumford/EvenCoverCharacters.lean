import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic

/-!
# Primitive characters of the even-degree cyclic covers

This module evaluates the fractional-part formula used in Appendix A, for the
eight-point cover and for the auxiliary cover `T'`. For the hyperelliptic curve
`T`, it checks the exponent range and multiplicities of the holomorphic basis
under the inverse of the indicated automorphism.
-/

namespace Mumford.EvenCoverCharacters

/-- Fractional part contributed by a branch exponent `a` to the label `ζ_d⁻ᵏ`. -/
def branchFraction (d k a : ℕ) : ℚ := Int.fract ((k : ℚ) * a / d)

theorem branchFraction_eq_mod (d k a : ℕ) :
    branchFraction d k a = (↑((k * a) % d) : ℚ) / d := by
  rw [branchFraction, ← Nat.cast_mul, Int.fract_div_natCast_eq_div_natCast_mod]

/-- The value of the eigendifferential formula for a nontrivial character. -/
def eigendifferentialCount (d k : ℕ) (exponents : List ℕ) : ℚ :=
  (exponents.map (branchFraction d k)).sum - 1

/-- Four points of each of the two branch exponents. -/
def eightPointExponents (m : ℕ) : List ℕ :=
  [m - 1, m - 1, m - 1, m - 1, 1, 1, 1, 1]

/-- The exponents at zero, one and infinity of `T'`. -/
def auxiliaryExponents (m : ℕ) : List ℕ := [2 * m - 1, m + 1, m]

theorem auxiliary_infinity_exponent {m : ℕ} (hm : 0 < m) :
    (2 * m - ((2 * m - 1 + (m + 1)) % (2 * m))) % (2 * m) = m := by
  have hsum : 2 * m - 1 + (m + 1) = 2 * m + m := by omega
  have hlt : m < 2 * m := by omega
  rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hlt, show 2 * m - m = m by omega,
    Nat.mod_eq_of_lt hlt]

private theorem index_odd {m k : ℕ} (hc : k.Coprime (2 * m)) :
    ∃ q : ℕ, k = 2 * q + 1 := by
  have h₂ := hc.of_dvd_right (show 2 ∣ 2 * m from dvd_mul_right 2 m)
  obtain ⟨q, hq⟩ := Nat.coprime_two_right.mp h₂
  exact ⟨q, by omega⟩

private theorem indexFraction_bounds {m k : ℕ} (hk₀ : 0 < k) (hk : k < m) :
    0 < (k : ℚ) / (2 * m) ∧ (k : ℚ) / (2 * m) < 1 / 2 := by
  have hm : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have hk₀' : (0 : ℚ) < k := by exact_mod_cast hk₀
  have hk' : (k : ℚ) < m := by exact_mod_cast hk
  exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩

theorem eightPoint_lower_fractions {m k : ℕ} (hk₀ : 0 < k) (hk : k < m)
    (hc : k.Coprime (2 * m)) :
    branchFraction (2 * m) k (m - 1) = 1 / 2 - (k : ℚ) / (2 * m) ∧
    branchFraction (2 * m) k 1 = (k : ℚ) / (2 * m) := by
  obtain ⟨q, hq⟩ := index_odd hc
  have hq' : (k : ℚ) = 2 * (q : ℚ) + 1 := by exact_mod_cast hq
  have hm : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨hl, hu⟩ := indexFraction_bounds hk₀ hk
  constructor
  · unfold branchFraction
    push_cast [show 1 ≤ m by omega]
    have he : (k : ℚ) * (m - 1) / (2 * m) = q + (1 / 2 - (k : ℚ) / (2 * m)) := by
      field_simp
      rw [hq']
      ring
    rw [he, Int.fract_natCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  · simpa [branchFraction] using Int.fract_eq_self.mpr
      ⟨hl.le, show (k : ℚ) / (2 * m) < 1 by linarith⟩

theorem auxiliary_lower_fractions {m k : ℕ} (hk₀ : 0 < k) (hk : k < m)
    (hc : k.Coprime (2 * m)) :
    branchFraction (2 * m) k (2 * m - 1) = 1 - (k : ℚ) / (2 * m) ∧
    branchFraction (2 * m) k (m + 1) = 1 / 2 + (k : ℚ) / (2 * m) ∧
    branchFraction (2 * m) k m = 1 / 2 := by
  obtain ⟨q, hq⟩ := index_odd hc
  have hq' : (k : ℚ) = 2 * (q : ℚ) + 1 := by exact_mod_cast hq
  have hm : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  obtain ⟨hl, hu⟩ := indexFraction_bounds hk₀ hk
  refine ⟨?_, ?_, ?_⟩
  · unfold branchFraction
    push_cast [show 1 ≤ 2 * m by omega]
    have he : (k : ℚ) * (2 * m - 1) / (2 * m) =
        (↑(k - 1) : ℚ) + (1 - (k : ℚ) / (2 * m)) := by
      push_cast [show 1 ≤ k by omega]
      field_simp
      ring
    rw [he, Int.fract_natCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  · unfold branchFraction
    push_cast
    have he : (k : ℚ) * (m + 1) / (2 * m) = q + (1 / 2 + (k : ℚ) / (2 * m)) := by
      field_simp
      rw [hq']
      ring
    rw [he, Int.fract_natCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  · unfold branchFraction
    push_cast
    have he : (k : ℚ) * m / (2 * m) = q + 1 / 2 := by
      field_simp
      rw [hq']
    rw [he, Int.fract_natCast_add, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]

theorem branchFraction_conjugate {d k a : ℕ} (hd : 0 < d) (hk : k ≤ d)
    (h : branchFraction d k a ≠ 0) :
    branchFraction d (d - k) a = 1 - branchFraction d k a := by
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have he : (↑(d - k) : ℚ) * a / d = (a : ℚ) + -((k : ℚ) * a / d) := by
    rw [Nat.cast_sub hk]
    field_simp
    ring
  unfold branchFraction at h ⊢
  rw [he, Int.fract_natCast_add, Int.fract_neg h]

theorem eightPoint_eigendifferential_counts {m k : ℕ} (hk₀ : 0 < k) (hk : k < m)
    (hc : k.Coprime (2 * m)) :
    eigendifferentialCount (2 * m) k (eightPointExponents m) = 1 ∧
    eigendifferentialCount (2 * m) (2 * m - k) (eightPointExponents m) = 5 := by
  obtain ⟨hl, hu⟩ := indexFraction_bounds hk₀ hk
  obtain ⟨h₁, h₂⟩ := eightPoint_lower_fractions hk₀ hk hc
  have h₁' := branchFraction_conjugate (by omega : 0 < 2 * m) (by omega : k ≤ 2 * m)
    (show branchFraction (2 * m) k (m - 1) ≠ 0 by rw [h₁]; linarith)
  have h₂' := branchFraction_conjugate (by omega : 0 < 2 * m) (by omega : k ≤ 2 * m)
    (show branchFraction (2 * m) k 1 ≠ 0 by rw [h₂]; linarith)
  simp only [eigendifferentialCount, eightPointExponents, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, h₁, h₂, h₁', h₂']
  constructor <;> ring

theorem auxiliary_eigendifferential_counts {m k : ℕ} (hk₀ : 0 < k) (hk : k < m)
    (hc : k.Coprime (2 * m)) :
    eigendifferentialCount (2 * m) k (auxiliaryExponents m) = 1 ∧
    eigendifferentialCount (2 * m) (2 * m - k) (auxiliaryExponents m) = 0 := by
  obtain ⟨hl, hu⟩ := indexFraction_bounds hk₀ hk
  obtain ⟨h₁, h₂, h₃⟩ := auxiliary_lower_fractions hk₀ hk hc
  have h₁' := branchFraction_conjugate (by omega : 0 < 2 * m) (by omega : k ≤ 2 * m)
    (show branchFraction (2 * m) k (2 * m - 1) ≠ 0 by rw [h₁]; linarith)
  have h₂' := branchFraction_conjugate (by omega : 0 < 2 * m) (by omega : k ≤ 2 * m)
    (show branchFraction (2 * m) k (m + 1) ≠ 0 by rw [h₂]; linarith)
  have h₃' := branchFraction_conjugate (by omega : 0 < 2 * m) (by omega : k ≤ 2 * m)
    (show branchFraction (2 * m) k m ≠ 0 by rw [h₃]; norm_num)
  simp only [eigendifferentialCount, auxiliaryExponents, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, h₁, h₂, h₃, h₁', h₂', h₃']
  constructor <;> ring

/-- The holomorphic dimensions at every primitive label, including the conjugate labels.
The corresponding total dimensions at a label are six and one after adding
the holomorphic dimension of its conjugate. -/
theorem primitive_eigendifferential_counts {m k : ℕ} (hm : 2 ≤ m) (hk₀ : 0 < k)
    (hk : k < 2 * m) (hc : k.Coprime (2 * m)) :
    eigendifferentialCount (2 * m) k (eightPointExponents m) = (if k < m then 1 else 5) ∧
    eigendifferentialCount (2 * m) k (auxiliaryExponents m) = (if k < m then 1 else 0) := by
  by_cases hlt : k < m
  · exact ⟨by simpa [hlt] using (eightPoint_eigendifferential_counts hk₀ hlt hc).1,
      by simpa [hlt] using (auxiliary_eigendifferential_counts hk₀ hlt hc).1⟩
  have hne : k ≠ m := by
    intro he
    rw [he] at hc
    have h := hc.of_dvd_right (show m ∣ 2 * m from dvd_mul_left m 2)
    have hm' : m = 1 := by simpa [Nat.Coprime] using h
    omega
  have hc' := (Nat.coprime_self_sub_left (show k ≤ 2 * m by omega)).2 hc
  have hk₀' : 0 < 2 * m - k := by omega
  have hk' : 2 * m - k < m := by omega
  have hs : 2 * m - (2 * m - k) = k := by omega
  exact ⟨by simpa [hlt, hs] using (eightPoint_eigendifferential_counts hk₀' hk' hc').2,
    by simpa [hlt, hs] using (auxiliary_eigendifferential_counts hk₀' hk' hc').2⟩

/-- The exponent `b₀` of the automorphism on the `y` coordinate of `T`. -/
def hyperellipticExponent (m : ℕ) : ℕ := if m % 2 = 1 then m else m + 1

theorem hyperellipticExponent_eq (m : ℕ) : hyperellipticExponent m = 2 * (m / 2) + 1 := by
  unfold hyperellipticExponent
  split <;> omega

/-- The three factors in the pullback of `x^(j-1) dx/y` under `ε`. -/
theorem hyperelliptic_differential_factor {U : Type*} [CommGroup U] (zeta : U)
    (m j : ℕ) (hj : 1 ≤ j) :
    (zeta ^ (-2 : ℤ)) ^ (j - 1) * zeta ^ (-2 : ℤ) /
      zeta ^ (-(hyperellipticExponent m : ℤ)) =
      zeta ^ ((hyperellipticExponent m : ℤ) - 2 * (j : ℤ)) := by
  rw [← zpow_natCast, ← zpow_mul, ← zpow_add, div_eq_mul_inv, ← zpow_sub]
  congr 1
  rw [Nat.cast_sub hj, Nat.cast_one]
  ring

/-- The inverse action on `x^(j-1) dx/y` has the label `ζ_d⁻ᵏ` exactly
when `b₀ = k + 2j`. Every lower primitive index occurs with multiplicity one. -/
theorem hyperelliptic_lower_label_existsUnique {m k : ℕ} (hk₀ : 0 < k) (hk : k < m)
    (hc : k.Coprime (2 * m)) :
    ∃! j : ℕ, 1 ≤ j ∧ j ≤ m / 2 ∧ hyperellipticExponent m = k + 2 * j := by
  obtain ⟨q, hq⟩ := index_odd hc
  rw [hyperellipticExponent_eq]
  refine ⟨m / 2 - q, ⟨by omega, by omega, by omega⟩, ?_⟩
  intro j hj
  omega

theorem hyperelliptic_basis_exponent_bounds {m j : ℕ} (hj₀ : 1 ≤ j) (hj : j ≤ m / 2) :
    0 < hyperellipticExponent m - 2 * j ∧ hyperellipticExponent m - 2 * j < m := by
  rw [hyperellipticExponent_eq]
  omega

/-- The two auxiliary curves have the same lower primitive holomorphic labels.
At each such label, the holomorphic basis of `T` contains a single matching form. -/
theorem auxiliary_agree_primitive_holomorphic_label {m k : ℕ} (hm : 2 ≤ m)
    (hk₀ : 0 < k) (hk : k < 2 * m) (hc : k.Coprime (2 * m)) :
    (∃! j : ℕ, 1 ≤ j ∧ j ≤ m / 2 ∧ hyperellipticExponent m = k + 2 * j) ↔
      eigendifferentialCount (2 * m) k (auxiliaryExponents m) = 1 := by
  rw [(primitive_eigendifferential_counts hm hk₀ hk hc).2]
  by_cases hlt : k < m
  · simpa [hlt] using hyperelliptic_lower_label_existsUnique hk₀ hlt hc
  · simp only [hlt, ite_false, zero_ne_one, iff_false]
    rintro ⟨j, ⟨hj₀, hj, he⟩, _⟩
    obtain ⟨_, ht⟩ := hyperelliptic_basis_exponent_bounds hj₀ hj
    omega

theorem degreeSix_primitive_indices {k : ℕ} (hk : k < 6) :
    k.Coprime 6 ↔ k = 1 ∨ k = 5 := by
  interval_cases k <;> decide

theorem degreeSix_counts :
    eigendifferentialCount 6 1 (eightPointExponents 3) = 1 ∧
    eigendifferentialCount 6 5 (eightPointExponents 3) = 5 ∧
    eigendifferentialCount 6 1 (auxiliaryExponents 3) = 1 ∧
    eigendifferentialCount 6 5 (auxiliaryExponents 3) = 0 := by
  exact ⟨(eightPoint_eigendifferential_counts (m := 3) (k := 1) (by decide)
    (by decide) (by decide)).1, (eightPoint_eigendifferential_counts (m := 3)
    (k := 1) (by decide) (by decide) (by decide)).2,
    auxiliary_eigendifferential_counts (m := 3) (k := 1) (by decide) (by decide) (by decide)⟩

theorem degreeSix_auxiliary_ramification :
    auxiliaryExponents 3 = [5, 4, 3] ∧
      ((auxiliaryExponents 3).map fun a => 6 - Nat.gcd 6 a).sum = 12 := by
  decide

theorem degreeSix_auxiliary_genus {g : ℕ}
    (h : 2 * (g : ℤ) - 2 = -2 * 6 +
      ↑(((auxiliaryExponents 3).map fun a => 6 - Nat.gcd 6 a).sum)) : g = 1 := by
  rw [degreeSix_auxiliary_ramification.2] at h
  omega

end Mumford.EvenCoverCharacters
