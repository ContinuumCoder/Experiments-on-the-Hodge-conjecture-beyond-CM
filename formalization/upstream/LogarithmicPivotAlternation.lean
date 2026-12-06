import OAI.Analysis.Foundations.NormedSpaceWedgeCovectors
import OAI.AlgebraicTopology.Kunneth.FinAlternatingProduct

/-! The actual determinant volume and the normalized exterior product
have identical conventions under restriction of complex scalars. -/

namespace MumfordUpstream.LogarithmicMeridian

open OAI.Analysis.Foundations.NormedSpaceWedgeCovectors.ContinuousAlternatingMap
open OAI.AlgebraicTopology.Kunneth
open FinAlternatingProduct.Constructions WedgeAlternating.Constructions

noncomputable section

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
private theorem wedgeCovectors_eq_altProduct {n : ℕ}
    (L : Fin n → E →L[ℂ] ℂ) (v : Fin n → E) :
    wedgeCovectors ℂ E L v =
      alternatingSum (fun x => ∏ i, L i (x i)) v := by
  unfold wedgeCovectors alternatingSum
  rw [ContinuousMultilinearMap.alternatization_apply_apply]
  apply Finset.sum_congr rfl
  intro σ hσ
  rfl

/-- The exact exterior product of two decomposable forms, with the
factorials in the native normalized wedge cancelled. -/
theorem covectorWedge_restrictScalars_wedgeCovectors (p q : ℕ)
    (L : Fin (p+q) → E →L[ℂ] ℂ) :
    CovectorWedge.Constructions.covectorWedge
      ((wedgeCovectors ℂ E (fun i : Fin p => L (Fin.castAdd q i))).restrictScalars ℝ)
      ((wedgeCovectors ℂ E (fun i : Fin q => L (Fin.natAdd p i))).restrictScalars ℝ) =
      (wedgeCovectors ℂ E L).restrictScalars ℝ := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [covectorWedge_eq_alternatingSum]
  let f (x : Fin p → E) : ℂ := ∏ i, L (Fin.castAdd q i) (x i)
  let g (x : Fin q → E) : ℂ := ∏ i, L (Fin.natAdd p i) (x i)
  have hf : (fun x : Fin p → E =>
      ((wedgeCovectors ℂ E (fun i : Fin p => L (Fin.castAdd q i))).restrictScalars ℝ) x) =
      alternatingSum f := funext (wedgeCovectors_eq_altProduct _)
  have hg : (fun x : Fin q → E =>
      ((wedgeCovectors ℂ E (fun i : Fin q => L (Fin.natAdd p i))).restrictScalars ℝ) x) =
      alternatingSum g := funext (wedgeCovectors_eq_altProduct _)
  change _ • alternatingSum (finBlockProduct (fun x =>
    ((wedgeCovectors ℂ E (fun i : Fin p => L (Fin.castAdd q i))).restrictScalars ℝ) x)
    (fun x => ((wedgeCovectors ℂ E (fun i : Fin q => L (Fin.natAdd p i))).restrictScalars ℝ) x)) v = _
  rw [hf,hg,alternatingSum_finBlock_left,alternatingSum_finBlock_right]
  have hP : finBlockProduct f g = fun (x : Fin (p+q) → E) => ∏ i, L i (x i) := by
    funext x
    exact (Fin.prod_univ_add (fun i : Fin (p+q) => L i (x i))).symm
  rw [hP,← wedgeCovectors_eq_altProduct]
  change ((((p.factorial : ℝ) * (q.factorial : ℝ))⁻¹) •
      (p.factorial • (q.factorial • wedgeCovectors ℂ E L v))) = _
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul, mul_assoc,
    inv_mul_cancel₀ (mul_ne_zero (by positivity) (by positivity)),one_smul]
  rfl

#print axioms covectorWedge_restrictScalars_wedgeCovectors

end
end MumfordUpstream.LogarithmicMeridian
