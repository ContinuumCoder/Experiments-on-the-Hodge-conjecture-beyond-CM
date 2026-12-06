import MumfordUpstream.CurveLefschetzExteriorSymbols

/-! Contraction of the wedge of a real two-form and a four-form. -/

namespace Mumford.Betti

open OAI.AlgebraicTopology.Kunneth.CovectorWedge.Constructions
open OAI.AlgebraicTopology.Kunneth.WedgeAlgebra.Constructions
open OAI.AlgebraicTopology.Kunneth.FinAlternatingProduct.Constructions
open OAI.AlgebraicTopology.Kunneth.WedgeAlternating.Constructions
open OAI.Analysis.DifferentialForms.Manifold.Basic
open OAI.Analysis.HodgeTheory.Decomposition.CovectorSymbolAction.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.SymbolDifferential.Constructions

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 4400000

theorem covectorWedge_four_two_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : FormValue E 4) (b : FormValue E 2) : covectorWedge a b = covectorWedge b a := by
  let τ : Equiv.Perm (Fin 6) := (finRotate 6).symm ^ 2
  have hs : Equiv.Perm.sign τ = 1 := by
    rw [show τ = (finRotate 6).symm ^ 2 from rfl, map_pow, pow_two, Int.units_mul_self]
  have h₁ (i : Fin 2) : τ (Fin.castAdd 4 i) = Fin.natAdd 4 i := by fin_cases i <;> decide
  have h₂ (i : Fin 4) : τ (Fin.natAdd 2 i) = Fin.castAdd 2 i := by fin_cases i <;> decide
  have hprod : (fun w => finBlockProduct b a (w ∘ τ)) = finBlockProduct a b := by
    funext w
    simp only [finBlockProduct, Function.comp_apply, h₁, h₂]
    exact mul_comm _ _
  ext v
  rw [covectorWedge_eq_alternatingSum, covectorWedge_eq_alternatingSum]
  have h := alternatingSum_permute (finBlockProduct b a) τ v
  rw [hs, one_smul, hprod] at h
  rw [h, mul_comm (↑(4 : ℕ).factorial : ℝ) (↑(2 : ℕ).factorial : ℝ)]

#print axioms covectorWedge_four_two_comm

end
end Mumford.Betti
