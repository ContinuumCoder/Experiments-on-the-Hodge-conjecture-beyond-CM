import MumfordUpstream.ProjectiveSchemeCycleComparison

/-! Generic points occurring in the pullback of a compact cycle to an
open come from actual supports of that compact cycle. -/

namespace MumfordUpstream.ProjectiveSchemeCycleComparison

open AlgebraicGeometry CategoryTheory TopologicalSpace OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Graded.GlobalSpecialization.BundleCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Open.GradedOverRestriction.BundleCycles
open MumfordUpstream.CurvePrincipalFiberTrace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev Variety := Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety

theorem exists_compactCycleSupport_of_openGradedRestriction_point
    (M : Variety) [IsNoetherian M.toOver.left] [MetrizableSpace M.analyticSpace]
    {U : CS} [IsNoetherian U.left] (j : U ⟶ M.toOver) [IsOpenImmersion j.left]
    (d : ℕ) (hd : d + 2 = Foundations.Scheme.TranscendenceDimension.schemeTranscendenceDimension M.structureMap)
    (w : RationalDimensionCycle M 2) (x : SchemeDimensionCyclePoint U.hom d)
    (hx : x ∈ (openOverGradedRestriction j d (projectiveToSchemeSurfaceCycle M d hd w)).support) :
    ∃ D ∈ w.support, D.genericPoint = j.left x.val := by
  let f := Integral.PresentationCycleComparison.BundleCycles.integralVarietyPresentationSupport M 2
  let g := PresentationGradedCycle.BundleCycles.presentationDimensionPoint M.presentation 2 d hd
  let e : DimensionCycleSupport M 2 ↪ SchemeDimensionCyclePoint M.structureMap d :=
    ⟨g ∘ f, fun a b h => Subtype.ext (irreducibleSetEquivPoints.injective (congrArg Subtype.val h))⟩
  let y := openOverDimensionPointEmbedding j d x
  have hy : projectiveToSchemeSurfaceCycle M d hd w y ≠ 0 := by
    have h := Finsupp.mem_support_iff.mp hx
    change projectiveToSchemeSurfaceCycle M d hd w y ≠ 0 at h
    exact h
  have he : projectiveToSchemeSurfaceCycle M d hd w = Finsupp.mapDomain e w := by
    change Finsupp.mapDomain g (Finsupp.mapDomain f w) = _
    rw [← Finsupp.mapDomain_comp]
    rfl
  rw [he] at hy
  have hMem : y ∈ w.support.map e := by
    rw [← Finsupp.support_mapDomain_embedding]
    exact Finsupp.mem_support_iff.mpr hy
  obtain ⟨D,hD,hDx⟩ := Finset.mem_map.mp hMem
  exact ⟨D,hD,congrArg Subtype.val hDx⟩

#print axioms exists_compactCycleSupport_of_openGradedRestriction_point

end
end MumfordUpstream.ProjectiveSchemeCycleComparison
