import MumfordUpstream.GaussianEquivariantSNCBoundary
import OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjectiveDecomposition

/-! Open and closed integral pieces of a smooth projective closed subscheme. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory TopologicalSpace Set Mumford.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

def smoothProjectiveIdealPresentation (W : Variety) (I : W.carrier.IdealSheafData)
    (hSmooth : Smooth (I.subschemeι ≫ W.structureMap)) : SmoothProjectivePresentation where
  carrier := I.subscheme
  structureMap := I.subschemeι ≫ W.structureMap
  projective := {
    ambientDimension := W.presentation.projective.ambientDimension
    embedding := I.subschemeι ≫ W.presentation.projective.embedding
    closedImmersion := inferInstance
    over_base := by rw [Category.assoc,W.presentation.projective.over_base] }
  smooth := hSmooth

/-- The pieces are the actual irreducible components, including all
components when a smooth intersection is disconnected. -/
def smoothIntersectionPiecesOfDimension (W : Variety) (I : W.carrier.IdealSheafData) (r : ℕ)
    (hSmooth : Smooth (I.subschemeι ≫ W.structureMap))
    (hDim : ∀ c : irreducibleComponents I.subscheme,
      ((smoothProjectiveIdealPresentation W I hSmooth).componentVariety c).complexDimension + r =
        W.complexDimension) : SmoothIntersectionPieces W I r := by
  let P := smoothProjectiveIdealPresentation W I hSmooth
  let : AlgebraicGeometry.IsNoetherian I.subscheme := P.projective.isNoetherian
  let : Fintype (irreducibleComponents I.subscheme) :=
    (NoetherianSpace.finite_irreducibleComponents (α := I.subscheme)).fintype
  let e := (Fintype.equivFin (irreducibleComponents I.subscheme)).symm
  refine {
    count := Fintype.card (irreducibleComponents I.subscheme)
    piece := fun c => P.componentVariety (e c)
    inclusion := fun c => P.componentInclusion (e c)
    overBase := fun c => P.componentInclusion_over (e c)
    openInclusion := fun _ => inferInstance
    closedInclusion := fun _ => inferInstance
    disjointInclusions := ?_
    cover := ?_
    dimension := fun c => hDim (e c) }
  · intro c d hcd
    have hd := P.componentInclusionsOfStalkDomains_disjoint P.stalk_isDomain
      (fun h => hcd (e.injective h))
    change Disjoint (P.componentInclusion (e c)).opensRange (P.componentInclusion (e d)).opensRange at hd
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hb : x ∈ (P.componentInclusion (e c)).opensRange ⊓ (P.componentInclusion (e d)).opensRange := ⟨hx,hy⟩
    rw [hd.eq_bot] at hb
    exact hb
  · apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ ⋃₀ irreducibleComponents I.subscheme := by
      rw [sUnion_irreducibleComponents]
      trivial
    obtain ⟨C,hC,hx⟩ := mem_sUnion.mp hx
    refine mem_iUnion.mpr ⟨e.symm ⟨C,hC⟩,?_⟩
    rw [e.apply_symm_apply]
    exact (P.componentInclusion_range ⟨C,hC⟩).symm ▸ hx

#print axioms smoothIntersectionPiecesOfDimension

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
