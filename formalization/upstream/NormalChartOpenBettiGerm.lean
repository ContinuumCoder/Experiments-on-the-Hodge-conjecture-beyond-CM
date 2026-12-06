import MumfordUpstream.ComplexOpenBettiCohomologySheaf
import MumfordUpstream.ComplexNormalChartStalk

/-! The degree-one Betti germ of the open complement at a point of a
smooth divisor is computed on the ordinary punctured normal line. -/

namespace MumfordUpstream.ComplexNormalChartCohomology

open CategoryTheory TopologicalSpace Opposite TopCat.Presheaf
open MumfordUpstream.ComplexOpenBettiCohomologySheaf
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.NormalPairRecenter
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.StalkRestrictionIso

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev Z : Set (TopCat.of ℂ) := {0}ᶜ

variable {M N E : Type} [TopologicalSpace N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : M → N} {x : M} (P : ImmersionNormalPair E ℂ f x) (U : Opens (TopCat.of N))
  (hU : (U : Set N) = (Set.range f)ᶜ)

private abbrev A := openBettiCohomologyPresheaf U.inclusion' 1
private abbrev V := (Opens.map U.inclusion').obj P.openNeighborhood

/-- The two presentations of the punctured chart have the same points
in the ambient space, with the subtypes taken in opposite orders. -/
def normalChartComplementPreimageIso : TopCat.of (V P U) ≅ TopCat.of P.relativeComplement where
  hom := TopCat.ofHom (by
    have hv (y : V P U) : (⟨y.val.val,y.property⟩ : P.neighborhood) ∈ P.relativeComplement := by
      change y.val.val ∈ (Set.range f)ᶜ
      rw [← hU]
      exact y.val.property
    exact ⟨_,((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
      (fun y : V P U => y.property)).subtype_mk hv⟩)
  inv := TopCat.ofHom (by
    have hv (y : P.relativeComplement) : y.val.val ∈ (U : Set N) := by
      rw [hU]
      exact y.property
    exact ⟨_,((continuous_subtype_val.comp continuous_subtype_val).subtype_mk hv).subtype_mk
      (fun y : P.relativeComplement => y.val.property)⟩)
  hom_inv_id := by ext y; rfl
  inv_hom_id := by ext y; rfl

private def localNormalMap : TopCat.of (V P U) ⟶ TopCat.of Z :=
  (normalChartComplementPreimageIso P U hU).hom ≫
    subspaceMap P.normalCoordinate P.normalCoordinate_mapsTo

private def localNormalBetti :
    Basic.singularCohomology C (TopCat.of Z) 1 ≅ (A U).obj (op P.openNeighborhood) :=
  normalChartComplexComplementIso P 1 (by decide) ≪≫
    (Functor.singularCohomologyFunctor C 1).mapIso (normalChartComplementPreimageIso P U hU).op

include hU

private theorem localNormalBetti_hom :
    (localNormalBetti P U hU).hom = Functor.singularCohomologyPullback C (localNormalMap P U hU) 1 := by
  change (normalChartComplexComplementIso P 1 (by decide)).hom ≫
    Functor.singularCohomologyPullback C (normalChartComplementPreimageIso P U hU).hom 1 = _
  rw [normalChartComplexComplementIso_hom, ← Functor.singularCohomologyPullback_comp]
  rfl

private theorem localNormalRestriction_isIso (Q : ImmersionNormalPair E ℂ f x)
    (hQP : Q.neighborhood ⊆ P.neighborhood) (hChart : Q.ambientChart = P.ambientChart) :
    IsIso ((A U).map (homOfLE (show Q.openNeighborhood ≤ P.openNeighborhood from hQP)).op) := by
  let j := homOfLE (show Q.openNeighborhood ≤ P.openNeighborhood from hQP)
  let k := (Opens.toTopCat (TopCat.of U)).map ((Opens.map U.inclusion').map j)
  let g := subspaceMap (𝟙 (TopCat.of N)) hQP
  have hg := P.normalCoordinate_comp_neighborhoodInclusion Q hQP hChart
  have hk : k ≫ localNormalMap P U hU = localNormalMap Q U hU := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro y
    apply Subtype.ext
    exact ConcreteCategory.congr_hom hg ⟨y.val.val,y.property⟩
  let p := localNormalBetti P U hU
  let q := localNormalBetti Q U hU
  let r := (A U).map j.op
  have h : p.hom ≫ r = q.hom := by
    change (localNormalBetti P U hU).hom ≫ Functor.singularCohomologyPullback C k 1 = _
    rw [localNormalBetti_hom,localNormalBetti_hom,← Functor.singularCohomologyPullback_comp,hk]
  let : IsIso (p.hom ≫ r) := h.symm ▸ q.isIso_hom
  exact IsIso.of_isIso_comp_left p.hom r

/-- The actual germ is an isomorphism, since shrinking the centered
normal chart leaves the normal-coordinate Betti line unchanged. -/
theorem normalChartOpenBettiGerm_isIso :
    IsIso ((A U).germ P.openNeighborhood (f x) P.point_mem_neighborhood) := by
  apply germ_isIso_of_cofinal_restrictions
  intro W hxW
  obtain ⟨r,hr,hle,hsub⟩ := P.exists_restrictRadius_subset W (W.isOpen.mem_nhds hxW)
  let Q := P.restrictRadius r hr hle
  let hQP := P.restrictRadius_neighborhood_subset r hr hle
  exact ⟨Q.openNeighborhood,Q.point_mem_neighborhood,hQP,hsub,
    localNormalRestriction_isIso P U hU Q hQP rfl⟩

#print axioms normalChartOpenBettiGerm_isIso

end
end MumfordUpstream.ComplexNormalChartCohomology
