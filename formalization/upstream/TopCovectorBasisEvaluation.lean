import OAI.Analysis.HodgeTheory.Decomposition.SymbolDifferential

/-! Comparison of top-degree covectors by one oriented basis evaluation. -/

namespace Mumford.Betti

open OAI.Analysis.DifferentialForms.Manifold.Basic
open OAI.Analysis.HodgeTheory.Decomposition.SymbolDifferential.Constructions

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3400

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A top-degree alternating covector is determined by its value
on an ordered basis. -/
theorem topCovector_eq_of_basis_eval_eq {n : ℕ} (B : Module.Basis (Fin n) ℝ E)
    (a b : FormValue E n) (h : a B = b B) : a = b := by
  let : FiniteDimensional ℝ E := B.finiteDimensional_of_finite
  let e := exteriorCoordinateEquiv B n
  apply e.injective
  ext t
  let j := Set.powersetCard.ofFinEmbEquiv.symm t
  have hj : Function.Bijective j :=
    ⟨j.injective, Finite.surjective_of_injective j.injective⟩
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective j hj
  have hσ : B ∘ j = B ∘ σ := rfl
  change exteriorCoordinateEquiv B n a t = exteriorCoordinateEquiv B n b t
  rw [exteriorCoordinateEquiv_apply, exteriorCoordinateEquiv_apply]
  change a (B ∘ j) = b (B ∘ j)
  rw [hσ]
  have ha : a (B ∘ σ) = σ.sign • a B := a.map_perm B σ
  have hb : b (B ∘ σ) = σ.sign • b B := b.map_perm B σ
  rw [ha, hb, h]

/-- A scalar ratio verified on one basis tuple gives the full
top-degree alternating map identity. -/
theorem topCovector_eq_smul_of_basis_eval {n : ℕ} (B : Module.Basis (Fin n) ℝ E)
    (a b : FormValue E n) (c : ℂ) (h : a B = c * b B) :
    a = c • b := by
  apply topCovector_eq_of_basis_eval_eq B
  exact h

#print axioms topCovector_eq_of_basis_eval_eq
#print axioms topCovector_eq_smul_of_basis_eval

end
end Mumford.Betti
