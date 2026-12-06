import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Derivative

/-! A pencil of polynomials with disjoint zero loci has simple zeros
away from finitely many parameters, if one member has a simple zero. -/

namespace Mumford

open scoped Polynomial

noncomputable section

variable {k : Type*} [Field k] [IsAlgClosed k]

theorem polynomialPencil_cofinite_simpleRoots (P Q : k[X])
    (hDisjoint : ∀ x : k, P.eval x = 0 → Q.eval x ≠ 0)
    (hSimple : ∃ x : k, P.eval x = 0 ∧ P.derivative.eval x ≠ 0) :
    ∃ bad : Set k, bad.Finite ∧ ∀ t ∉ bad, ∀ x : k,
      (P + Polynomial.C t * Q).eval x = 0 →
        (P + Polynomial.C t * Q).derivative.eval x ≠ 0 := by
  let W := P.derivative * Q - P * Q.derivative
  have hW : W ≠ 0 := by
    obtain ⟨x, hx, hx'⟩ := hSimple
    have he : W.eval x = P.derivative.eval x * Q.eval x := by
      simp only [W, Polynomial.eval_sub, Polynomial.eval_mul, hx, zero_mul, sub_zero]
    intro hz
    rw [hz, Polynomial.eval_zero] at he
    exact mul_ne_zero hx' (hDisjoint x hx) he.symm
  let f (x : k) := -P.eval x / Q.eval x
  refine ⟨f '' (Polynomial.rootSet W k), (Polynomial.rootSet_finite (p := W) k).image f, ?_⟩
  intro t ht x hRoot hDeriv
  have h₀ : P.eval x + t * Q.eval x = 0 := by
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using hRoot
  have h₁ : P.derivative.eval x + t * Q.derivative.eval x = 0 := by
    simpa only [Polynomial.derivative_add, Polynomial.derivative_C_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C] using hDeriv
  have hQ : Q.eval x ≠ 0 := by
    intro hzero
    have hP : P.eval x = 0 := by simpa only [hzero, mul_zero, add_zero] using h₀
    exact hDisjoint x hP hzero
  have hx : W.eval x = 0 := by
    simp only [W, Polynomial.eval_mul, Polynomial.eval_sub]
    linear_combination Q.eval x * h₁ - Q.derivative.eval x * h₀
  apply ht
  refine ⟨x, Polynomial.mem_rootSet.mpr ⟨hW, hx⟩, (div_eq_iff hQ).mpr ?_⟩
  linear_combination -h₀

/-- In the same pencil, assume the reference polynomial has a nonzero
coefficient of positive degree. A finite further exclusion gives a
simple root for every remaining member. -/
theorem polynomialPencil_cofinite_exists_simpleRoot (P Q : k[X])
    (hDisjoint : ∀ x : k, P.eval x = 0 → Q.eval x ≠ 0)
    (hSimple : ∃ x : k, P.eval x = 0 ∧ P.derivative.eval x ≠ 0)
    (n : ℕ) (hn : n ≠ 0) (hCoeff : P.coeff n ≠ 0) :
    ∃ bad : Set k, bad.Finite ∧ ∀ t ∉ bad, ∃ x : k,
      (P + Polynomial.C t * Q).eval x = 0 ∧
        (P + Polynomial.C t * Q).derivative.eval x ≠ 0 := by
  obtain ⟨bad, hf, h⟩ := polynomialPencil_cofinite_simpleRoots P Q hDisjoint hSimple
  let b := -P.coeff n / Q.coeff n
  refine ⟨insert b bad, hf.insert b, ?_⟩
  intro t ht
  let F := P + Polynomial.C t * Q
  have hF : F.coeff n ≠ 0 := by
    intro hz
    have he : P.coeff n + t * Q.coeff n = 0 := by
      simpa only [F, Polynomial.coeff_add, Polynomial.coeff_C_mul] using hz
    have hQ : Q.coeff n ≠ 0 := by
      intro hq
      exact hCoeff (by simpa only [hq, mul_zero, add_zero] using he)
    have htb : b = t := (div_eq_iff hQ).mpr (by linear_combination -he)
    exact ht (Set.mem_insert_iff.mpr (Or.inl htb.symm))
  have hDeg : F.degree ≠ 0 := by
    intro he
    have hd := Polynomial.le_degree_of_ne_zero hF
    rw [he] at hd
    exact hn (Nat.eq_zero_of_le_zero (by exact_mod_cast hd))
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root F hDeg
  have htb : t ∉ bad := fun hm => ht (Set.mem_insert_iff.mpr (Or.inr hm))
  exact ⟨x, hx, h t htb x hx⟩

#print axioms polynomialPencil_cofinite_exists_simpleRoot

end
end Mumford
