import Mumford.ThomOpenBases
import OAI.AlgebraicTopology.Cohomology.Singular.FiniteCoproduct
import OAI.AlgebraicTopology.Cohomology.Singular.Contractible

/-! # Contractible branches around finite marked sets -/

namespace MumfordUpstream.FiniteBranchNeighborhoods

open CategoryTheory CategoryTheory.Limits Set TopologicalSpace
open OAI.AlgebraicTopology.Cohomology.Singular
open Mumford.ThomOpenBases

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev Q := ModuleCat.of ℚ ℚ

/-- A finite marked set has an open neighborhood whose positive-degree
ordinary rational cohomology vanishes. -/
theorem exists_open_neighborhood_singularCohomology_isZero {X : TopCat.{0}} [T2Space X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    (F : Set X) (hF : F.Finite) :
    ∃ U : Opens X, F ⊆ U ∧ ∀ n : ℕ, n ≠ 0 → IsZero (Basic.singularCohomology Q (TopCat.of U) n) := by
  classical
  obtain ⟨V, hV, hD⟩ := hF.t2_separation
  choose W hW hC hL using fun s : F => charted_contractibleOpenBasis (E := E) s.val
    ⟨V s.val, (hV s.val).2⟩ (hV s.val).1
  let g : (Σ s : F, (W s : Type)) → X := fun v => v.2.val
  have hg : Function.Injective g := by
    rintro ⟨i, x⟩ ⟨j, y⟩ he
    have hij : i = j := by
      apply Subtype.ext
      by_contra h
      have hix : x.val ∈ V i.val := hL i x.property
      have hjy : y.val ∈ V j.val := hL j y.property
      change x.val = y.val at he
      exact Set.disjoint_left.mp (hD i.property j.property h) hix (he.symm ▸ hjy)
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext he)
  have hgOpen : IsOpenMap g := isOpenMap_sigma.mpr fun s => (W s).isOpen.isOpenMap_subtype_val
  let hgEmbed := Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_sigma fun _ => continuous_subtype_val : Continuous g) hg hgOpen
  let U : Opens X := ⟨range g, hgEmbed.isOpen_range⟩
  refine ⟨U, ?_, ?_⟩
  · intro x hx
    let s : F := ⟨x, hx⟩
    exact ⟨⟨s, ⟨x, hW s⟩⟩, rfl⟩
  · intro n hn
    let e : TopCat.of (Σ s : F, (W s : Type)) ≅ TopCat.of U := TopCat.isoOfHomeo hgEmbed.isEmbedding.toHomeomorph
    let A (s : F) := TopCat.of (W s)
    let h := FiniteCoproduct.singularSigmaCohomologyEquiv A Q n
    have hs (i : F) (c : Basic.singularCohomology Q (A i) n) : c = 0 := by
      let : ContractibleSpace (W i) := hC i
      exact Contractible.singularCohomology_eq_zero_of_contractible Q (A i) n hn c
    have hS : Subsingleton (Basic.singularCohomology Q (TopCat.of (Σ s : F, (W s : Type))) n) := by
      refine ⟨fun a b => h.injective ?_⟩
      funext i
      exact (hs i (h a i)).trans (hs i (h b i)).symm
    let : Subsingleton (Basic.singularCohomology Q (TopCat.of (Σ s : F, (W s : Type))) n) := hS
    have hz : IsZero (Basic.singularCohomology Q (TopCat.of (Σ s : F, (W s : Type))) n) :=
      ModuleCat.isZero_of_subsingleton _
    exact hz.of_iso ((Functor.singularCohomologyFunctor Q n).mapIso e.op)

#print axioms exists_open_neighborhood_singularCohomology_isZero

end

end MumfordUpstream.FiniteBranchNeighborhoods
