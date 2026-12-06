import MumfordUpstream.CubicBranchParameterFibres
import MumfordUpstream.CubicFamilyIntrinsicOrdinaryDeck

/-! The certified Zariski open of branches supports the equivariant
ordinary intersection-cohomology comparison. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory MvPolynomial Set
open Mumford.Cubic Mumford.CubicPlaneConfiguration

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

private def equivariantPointComparison (u : CubicPlaneParameter) : Prop :=
  ∃ e : cubicFamilyIntersectionCohomology u 4 ≃ₗ[ℚ] cubicFamilyOrdinaryPointKernel u,
    ∀ x, (e (cubicFamilyIH4Sign u x)).val = cubicFamilyRelativeDeck u 6 (e x).val

private theorem equivariantPointComparison_of_jacobian (u : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients u.rows u.2) = range (movingSectionAmbientPoint u.rows u.2)) :
    equivariantPointComparison u :=
  ⟨cubicFamilyIH4OrdinaryPointKernelDeckEquiv u hJ, cubicFamilyIH4OrdinaryPointKernelDeckEquiv_deck u hJ⟩

/-- The comparison holds on a nonempty open of ordered branch
configurations, with finitely many exceptions for each positive power
of the fixed parameter. -/
theorem exists_branchOpen_cofinite_equivariantOrdinaryPointKernel :
    ∃ g : MvPolynomial IncidenceIndex ℂ, g ≠ 0 ∧ ∀ p : IncidenceIndex → ℂ, eval p g ≠ 0 →
    ∀ m : ℕ, 0 < m → ∃ bad : Set ℂ, bad.Finite ∧ ∀ c ∉ bad,
      let t : CubicBranchParameter := Sum.elim p (fun _ => c ^ m)
      c ≠ 0 ∧ Function.Injective p ∧ t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
        equivariantPointComparison t.toPlaneParameter := by
  obtain ⟨g,hg,h⟩ := exists_branchOpen_cofinite_fixedCubic
  refine ⟨g,hg,fun p hp m hm => ?_⟩
  obtain ⟨bad,hfin,hgood⟩ := h p hp m hm
  refine ⟨bad,hfin,fun c hc => ?_⟩
  obtain ⟨h₁,h₂,h₃,hJ⟩ := hgood c hc
  let t : CubicBranchParameter := Sum.elim p (fun _ => c ^ m)
  exact ⟨h₁,h₂,h₃,equivariantPointComparison_of_jacobian t.toPlaneParameter hJ⟩

#print axioms exists_branchOpen_cofinite_equivariantOrdinaryPointKernel

end

end MumfordUpstream.CubicAmbientTopology
