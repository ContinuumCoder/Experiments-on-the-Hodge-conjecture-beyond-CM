import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! A resultant excludes common roots away from finitely many parameter
values. The auxiliary polynomial is allowed to drop degree at the
reference fibre. -/

namespace Mumford

open Polynomial
open scoped Polynomial

noncomputable section

variable {k : Type*} [Field k] [IsAlgClosed k]

private abbrev specialise (t : k) (F : k[X][X]) : k[X] :=
  F.map (Polynomial.evalRingHom t)

/-- Suppose the first polynomial has its generic degree at the reference
parameter and the two reference polynomials have no common root. This
remains true after excluding a finite set of parameters. -/
theorem polynomialFibres_cofinite_noCommonRoot (F G : k[X][X]) (t₀ : k)
    (hLead : F.leadingCoeff.eval t₀ ≠ 0)
    (hSep : ∀ y : k, (specialise t₀ F).eval y = 0 → (specialise t₀ G).eval y ≠ 0) :
    ∃ bad : Set k, bad.Finite ∧ ∀ t ∉ bad,
      (specialise t F).natDegree = F.natDegree ∧
        ∀ y : k, (specialise t F).eval y = 0 → (specialise t G).eval y ≠ 0 := by
  let R := resultant F G F.natDegree G.natDegree
  have hDeg (t : k) (ht : F.leadingCoeff.eval t ≠ 0) : (specialise t F).natDegree = F.natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero _ ht
  have hLc (t : k) (ht : F.leadingCoeff.eval t ≠ 0) : (specialise t F).leadingCoeff ≠ 0 := by
    rw [← coeff_natDegree, hDeg t ht, coeff_map, coeff_natDegree]
    exact ht
  have hFormula (t : k) (ht : F.leadingCoeff.eval t ≠ 0) :
      R.eval t = (specialise t F).leadingCoeff ^ G.natDegree *
        ((specialise t F).roots.map ((specialise t G).eval)).prod := by
    calc
      _ = resultant (specialise t F) (specialise t G) F.natDegree G.natDegree :=
        (resultant_map_map F G F.natDegree G.natDegree (Polynomial.evalRingHom t)).symm
      _ = _ := by
        rw [← hDeg t ht]
        exact resultant_eq_prod_eval _ _ _ (Polynomial.natDegree_map_le) (IsAlgClosed.splits _)
  have hR₀ : R.eval t₀ ≠ 0 := by
    rw [hFormula t₀ hLead]
    apply mul_ne_zero (pow_ne_zero _ (hLc t₀ hLead))
    intro hzero
    obtain ⟨y, hy, hY⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hzero)
    have hRoot : (specialise t₀ F).eval y = 0 :=
      (mem_roots (leadingCoeff_ne_zero.mp (hLc t₀ hLead))).mp hy
    exact hSep y hRoot hY
  let B := F.leadingCoeff * R
  have hB : B ≠ 0 := by
    intro hz
    have he := congrArg (Polynomial.eval t₀) hz
    exact mul_ne_zero hLead hR₀ (by simpa only [B, eval_mul, eval_zero] using he)
  refine ⟨B.rootSet k, rootSet_finite (p := B) k, ?_⟩
  intro t ht
  have hB' : F.leadingCoeff.eval t * R.eval t ≠ 0 := by
    intro hE
    have hRoot : B.eval t = 0 := by simpa only [B, eval_mul] using hE
    exact ht (mem_rootSet.mpr ⟨hB, hRoot⟩)
  have hL : F.leadingCoeff.eval t ≠ 0 := fun h => hB' (by rw [h, zero_mul])
  refine ⟨hDeg t hL, ?_⟩
  intro y hy hz
  have hy' := (mem_roots (leadingCoeff_ne_zero.mp (hLc t hL))).mpr hy
  have hProd : ((specialise t F).roots.map ((specialise t G).eval)).prod = 0 :=
    Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨y, hy', hz⟩)
  exact hB' (by rw [hFormula t hL, hProd, mul_zero, mul_zero])

#print axioms polynomialFibres_cofinite_noCommonRoot

end
end Mumford
