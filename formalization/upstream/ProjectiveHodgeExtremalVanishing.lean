import MumfordUpstream.AlgebraicTopFiltrationVanishing
import OAI.AlgebraicGeometry.Comparison.Betti.Projective.Components

/-! Global algebraic differential-form vanishing kills the two extremal
Hodge pieces of the actual projective Betti cohomology. -/

namespace MumfordUpstream.ProjectiveHodgeExtremalVanishing

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.Analysis.HodgeTheory.Decomposition.Core.Constructions
open MumfordUpstream.AlgebraicTopFiltrationVanishing MumfordUpstream.NativeGlobalFormPullback

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable (P : SmoothProjectivePresentation)

local instance : Smooth P.toOver.hom := P.smooth
local instance : IsProper P.toOver.hom := P.projective.isProper

theorem projective_hodgeTop_eq_bot_of_no_globalForms (k : ℕ)
    (h : ∀ ω : FormSection P.toOver (k : ℤ), ω = 0) :
    Target.projectiveBettiHodgeFiltration P k (k : ℤ) = ⊥ := by
  rw [← Projective.Components.smoothProjective_hodgeFiltration_comparison P k (k : ℤ)]
  change (OAI.NumberTheory.PadicHodge.GeometricComparison.FilteredComplexAdapter.FormsAdapter.filtration66
    P.toOver k (k : ℤ)).map _ = ⊥
  rw [algebraicTopFiltration_eq_bot_of_no_globalForms P.toOver k h, Submodule.map_bot]

theorem projective_extremalHodgePieces_eq_bot_of_no_globalForms (k : ℕ)
    (h : ∀ ω : FormSection P.toOver (k : ℤ), ω = 0) :
    hodgePiece P k ⟨(k,0), by simp⟩ = ⊥ ∧ hodgePiece P k ⟨(0,k), by simp⟩ = ⊥ := by
  let i : Bidegree k := ⟨(k,0), by simp⟩
  have hpiece : hodgePiece P k i = ⊥ := by
    apply le_antisymm _ bot_le
    rw [← projective_hodgeTop_eq_bot_of_no_globalForms P k h,
      Projective.Filtration.projectiveBettiHodgeFiltration_eq_hodgeSum]
    exact le_iSup_of_le i (le_iSup_of_le (by exact le_rfl) le_rfl)
  refine ⟨hpiece,?_⟩
  change hodgePiece P k (swapBidegree i) = ⊥
  apply le_antisymm _ bot_le
  intro z hz
  have hc := bettiConjugation_mem_swap P k (swapBidegree i) z hz
  rw [swapBidegree_involutive, hpiece] at hc
  rw [Submodule.mem_bot] at hc ⊢
  apply (bettiConjugation_involutive P k).injective
  rw [hc, map_zero]

theorem projective_degreeTwo_hodgePiece_diagonal_eq_top
    (h : ∀ ω : FormSection P.toOver 2, ω = 0) :
    hodgePiece P 2 ⟨(1,1), rfl⟩ = ⊤ := by
  obtain ⟨h20,h02⟩ := projective_extremalHodgePieces_eq_bot_of_no_globalForms P 2 h
  apply top_unique
  rw [← (OAI.Analysis.HodgeTheory.Decomposition.Constructions.hodge_decomposition_and_filtration
    P 2).1.submodule_iSup_eq_top]
  apply iSup_le
  rintro ⟨⟨p,q⟩,hpq⟩
  change p + q = 2 at hpq
  have hp : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  rcases hp with hp | hp | hp <;> subst p
  · have hq : q = 2 := by omega
    subst q
    rw [h02]
    exact bot_le
  · have hq : q = 1 := by omega
    subst q
    exact le_rfl
  · have hq : q = 0 := by omega
    subst q
    rw [h20]
    exact bot_le

#print axioms projective_degreeTwo_hodgePiece_diagonal_eq_top

end
end MumfordUpstream.ProjectiveHodgeExtremalVanishing
