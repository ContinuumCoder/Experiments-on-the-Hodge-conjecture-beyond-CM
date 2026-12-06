import MumfordUpstream.CompactCycleSupportReadout
import MumfordUpstream.CompactSurfaceSupportTest

/-! A point specializing from an open cycle lies in the image of one
of the compact support resolutions. -/

namespace MumfordUpstream.ProjectiveSchemeCycleComparison

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Mumford.Betti
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.Divisors.LineBundles.Graded.GlobalSpecialization.BundleCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Open.GradedOverRestriction.BundleCycles
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.CycleResolution.CM.Abelian

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase

/-- Resolve the finitely many closed supports of the compact cycle.
Every specialization of a point occurring in its open cycle is covered
by at least one of these actual threefolds. -/
theorem exists_resolvedSurfaceSupports_cover_specializations
    (resolve : ResolutionInput) (M : Variety) (hM : M.complexDimension = 5)
    [IsNoetherian M.toOver.left] [MetrizableSpace M.analyticSpace]
    {U : CS} [IsNoetherian U.left] (j : U ⟶ M.toOver) [IsOpenImmersion j.left]
    (hd : 3 + 2 = Foundations.Scheme.TranscendenceDimension.schemeTranscendenceDimension M.structureMap)
    (w : RationalDimensionCycle M 2) :
    ∃ (R : w.support → Variety) (a : ∀ D, (R D).toOver ⟶ M.toOver),
      (∀ D, (R D).complexDimension = 3) ∧
      (∀ D, IsProper (a D).left) ∧
      ∀ (x : SchemeDimensionCyclePoint U.hom 3),
        x ∈ (openOverGradedRestriction j 3 (projectiveToSchemeSurfaceCycle M 3 hd w)).support →
        ∀ y : U.left, x.val ⤳ y → ∃ D, j.left y ∈ Set.range (a D).left := by
  classical
  choose R r a hR _ hf hComp _ hSurj _ using
    fun D : w.support => exists_compactSurfaceSupportTest resolve hM D.val
  refine ⟨R,a,hR,hf,?_⟩
  intro x hx y hxy
  obtain ⟨E,hE,hη⟩ := exists_compactCycleSupport_of_openGradedRestriction_point M j 3 hd w x hx
  let D : w.support := ⟨E,hE⟩
  have hSpec := hxy.map j.left.continuous
  rw [← hη, specializes_iff_mem_closure, E.genericPoint_spec] at hSpec
  have hIn : j.left y ∈ Set.range E.inclusion := by
    change j.left y ∈ Set.range (reducedSupportι E.val)
    rwa [range_reducedSupportι]
  obtain ⟨z,hz⟩ := hIn
  obtain ⟨t,ht⟩ := hSurj D z
  refine ⟨D,t,?_⟩
  change (a D).left t = _
  rw [← hComp D]
  change E.inclusion ((r D).left t) = _
  rw [ht]
  exact hz

#print axioms exists_resolvedSurfaceSupports_cover_specializations

end
end MumfordUpstream.ProjectiveSchemeCycleComparison
