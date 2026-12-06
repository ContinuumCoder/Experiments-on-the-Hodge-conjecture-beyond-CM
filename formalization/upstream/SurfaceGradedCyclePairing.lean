import MumfordUpstream.ProjectiveSchemeCycleComparison
import MumfordUpstream.SurfaceFibreSupportPullback

/-! Pairing with a dimension-graded surface cycle is tested on the
actual irreducible supports of that cycle. -/

namespace MumfordUpstream.ProjectiveSchemeCycleComparison

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Mumford.Betti
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Divisors.LineBundles.Graded.GlobalSpecialization.BundleCycles

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

variable (F : Variety) [IsNoetherian F.toOver.left] [MetrizableSpace F.analyticSpace]
  (hF : F.complexDimension = 4)

private abbrev dF : 2 + 2 = TranscendenceDimension.schemeTranscendenceDimension F.structureMap :=
  hF.symm.trans F.complexDimension_eq_transcendenceDimension

abbrev surfaceCycleSchemePoint : DimensionCycleSupport F 2 → SchemeDimensionCyclePoint F.toOver.hom 2 :=
  PresentationGradedCycle.BundleCycles.presentationDimensionPoint F.presentation 2 2 (dF F hF) ∘
    Integral.PresentationCycleComparison.BundleCycles.integralVarietyPresentationSupport F 2

@[simp] theorem surfaceCycleSchemePoint_val (D : DimensionCycleSupport F 2) :
    (surfaceCycleSchemePoint F hF D).val = D.genericPoint := rfl

private theorem cyclePoint_bijective : Function.Bijective (surfaceCycleSchemePoint F hF) := by
  constructor
  · intro a b h
    exact Subtype.ext (irreducibleSetEquivPoints.injective (congrArg Subtype.val h))
  · intro x
    let W := irreducibleSetEquivPoints.symm x.val
    have hcodim : dimensionCodimension F W = 2 := by
      change TranscendenceDimension.schemeTranscendenceDimension F.structureMap -
        SupportDimension.supportTranscendenceDimension W F.structureMap = 2
      rw [show SupportDimension.supportTranscendenceDimension W F.structureMap = 2 from x.property,
        ← dF F hF]
    exact ⟨⟨W,hcodim⟩,Subtype.ext (irreducibleSetEquivPoints.apply_symm_apply _)⟩

theorem pairing_schemeGradedSurfaceCycle_eq_zero
    (z : SchemeDimensionCyclePoint F.toOver.hom 2 →₀ ℚ) (u : F.rationalCohomology 4)
    (h : ∀ D : DimensionCycleSupport F 2,
      surfaceCycleSchemePoint F hF D ∈ z.support → pairing F 4 4 (by omega) D.rationalCycleClass u = 0) :
    pairing F 4 4 (by omega)
      (GradedAbsoluteClass.BundleCycles.schemeGradedAbsoluteCycleClass F.toOver 2 2 (dF F hF) z) u = 0 := by
  classical
  let e : DimensionCycleSupport F 2 ↪ SchemeDimensionCyclePoint F.toOver.hom 2 :=
    ⟨surfaceCycleSchemePoint F hF,(cyclePoint_bijective F hF).1⟩
  obtain ⟨w,hw⟩ := Finsupp.mapDomain_surjective (cyclePoint_bijective F hF).2 z
  have he : projectiveToSchemeSurfaceCycle F 2 (dF F hF) w = z := by
    change Finsupp.mapDomain _ (Finsupp.mapDomain _ w) = z
    rw [← Finsupp.mapDomain_comp]
    exact hw
  have hClass := DFunLike.congr_fun (projectiveSurfaceCycleClass_eq_scheme F 2 (dF F hF)) w
  change GradedAbsoluteClass.BundleCycles.schemeGradedAbsoluteCycleClass F.toOver 2 2 (dF F hF)
    (projectiveToSchemeSurfaceCycle F 2 (dF F hF) w) = F.rationalCycleClass 2 w at hClass
  rw [← he, hClass]
  change ((pairingLinear F 4 4 (by omega)).flip u) (F.rationalCycleClass 2 w) = 0
  rw [F.rationalCycleClass_apply, Finsupp.sum, map_sum]
  apply Finset.sum_eq_zero
  intro D hD
  rw [map_smul]
  have hp : surfaceCycleSchemePoint F hF D ∈ z.support := by
    rw [← hw]
    change e D ∈ (Finsupp.mapDomain e w).support
    rw [Finsupp.support_mapDomain_embedding]
    exact Finset.mem_map.mpr ⟨D,hD,rfl⟩
  change w D • pairing F 4 4 (by omega) D.rationalCycleClass u = 0
  rw [h D hp, smul_zero]

#print axioms pairing_schemeGradedSurfaceCycle_eq_zero

end
end MumfordUpstream.ProjectiveSchemeCycleComparison
