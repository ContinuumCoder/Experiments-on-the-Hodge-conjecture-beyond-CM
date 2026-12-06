import OAI.Analysis.HodgeTheory.Decomposition.SymbolDifferential

/-! The de Rham exterior symbol on a tuple of distinct basis vectors. -/

namespace Mumford.Betti

open OAI.Analysis.DifferentialForms.Manifold.Basic
open OAI.Analysis.HodgeTheory.Decomposition.SymbolDifferential.Constructions

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq I]

private theorem basisCoord_eval_ne (b : Module.Basis I ℝ E) {i j : I} (h : i ≠ j) :
    (b.coord i).toContinuousLinearMap (b j) = 0 := by
  change b.repr (b j) i = 0
  rw [b.repr_self, Finsupp.single_apply, ite_eq_right h.symm]

/-- An exterior coordinate symbol vanishes on a basis tuple that
does not contain its coordinate. -/
theorem exteriorSymbol_eval_basis_absent (b : Module.Basis I ℝ E) (n : ℕ)
    (u : Fin (n + 1) → I) (i : I) (h : ∀ j, i ≠ u j) (a : FormValue E n) :
    exteriorDifferentialSymbol n (b.coord i).toContinuousLinearMap a (b ∘ u) = 0 := by
  rw [exteriorDifferentialSymbol_apply]
  apply Finset.sum_eq_zero
  intro j _
  change (-1 : ℤ) ^ j.val • ((b.coord i).toContinuousLinearMap (b (u j)) • _) = 0
  rw [basisCoord_eval_ne b (h j), zero_smul, smul_zero]

/-- A symbol present in a tuple of distinct basis vectors removes
its slot, with the alternating sign of that position. -/
theorem exteriorSymbol_eval_basis_present (b : Module.Basis I ℝ E) (n : ℕ)
    (u : Fin (n + 1) → I) (hu : Function.Injective u) (p : Fin (n + 1)) (a : FormValue E n) :
    exteriorDifferentialSymbol n (b.coord (u p)).toContinuousLinearMap a (b ∘ u) =
      (-1 : ℤ) ^ p.val • a (b ∘ u ∘ p.succAbove) := by
  rw [exteriorDifferentialSymbol_apply, Finset.sum_eq_single p]
  · have hp : (b.coord (u p)).toContinuousLinearMap (b (u p)) = 1 := by
      change b.repr (b (u p)) (u p) = 1
      rw [b.repr_self, Finsupp.single_eq_same]
    change (-1 : ℤ) ^ p.val • ((b.coord (u p)).toContinuousLinearMap (b (u p)) • _) = _
    rw [hp, one_smul]
    rfl
  · intro q _ hq
    change (-1 : ℤ) ^ q.val • ((b.coord (u p)).toContinuousLinearMap (b (u q)) • _) = 0
    rw [basisCoord_eval_ne b (fun h => hq (hu h).symm), zero_smul, smul_zero]
  · simp

/-- Applying two exterior symbols on adjacent basis positions
removes the two slots without a sign. The second index is measured
after removing the first index. -/
theorem exteriorDoubleSymbol_eval_adjacent_basis (b : Module.Basis I ℝ E) (n : ℕ)
    (u : Fin ((n + 1) + 1) → I) (hu : Function.Injective u)
    (p : Fin ((n + 1) + 1)) (q : Fin (n + 1)) (h : p.val = q.val)
    (a : FormValue E n) :
    exteriorDifferentialSymbol (n + 1) (b.coord (u p)).toContinuousLinearMap
      (exteriorDifferentialSymbol n (b.coord (u (p.succAbove q))).toContinuousLinearMap a) (b ∘ u) =
      a (b ∘ u ∘ p.succAbove ∘ q.succAbove) := by
  rw [exteriorSymbol_eval_basis_present b (n + 1) u hu p]
  let v := u ∘ p.succAbove
  have hv : Function.Injective v := hu.comp (Fin.succAbove_right_injective (p := p))
  change (-1 : ℤ) ^ p.val • exteriorDifferentialSymbol n (b.coord (v q)).toContinuousLinearMap a (b ∘ v) = _
  rw [exteriorSymbol_eval_basis_present b n v hv q, smul_smul, h, ← pow_add]
  rw [show q.val + q.val = 2 * q.val by omega, pow_mul]
  norm_num <;> rfl

#print axioms exteriorSymbol_eval_basis_absent
#print axioms exteriorSymbol_eval_basis_present
#print axioms exteriorDoubleSymbol_eval_adjacent_basis

end
end Mumford.Betti
