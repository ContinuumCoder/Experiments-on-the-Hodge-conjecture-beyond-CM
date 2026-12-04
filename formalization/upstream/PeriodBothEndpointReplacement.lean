import MumfordUpstream.AdjacentIntervalReplacement

/-! Replacing both ends of an actual rational interval difference
leaves the same ambient homology class. -/

namespace MumfordUpstream

open CategoryTheory
open Mumford.CyclicPeriodField
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeChainD.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeScalarChains.Cycles

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

private abbrev C (X : TopCat.{0}) := Evaluation.singularScalarChains (R := ℚ) X

theorem periodEdge_split_middle {X : TopCat.{0}} (p : TopCat.I ⟶ X)
    (s t : unitInterval) (hst : s ≤ t) :
    ∃ z : (C X).X 2, (C X).d 2 1 z =
      periodEdge (R := ℚ) (affineTimePath 0 s ≫ p) +
      periodEdge (R := ℚ) (affineTimePath s t ≫ p) +
      periodEdge (R := ℚ) (affineTimePath t 1 ≫ p) -
      periodEdge (R := ℚ) p := by
  let cuts := threeIntervalCuts s t
  obtain ⟨z,hz⟩ := singularPathEdge_finite_subdivide (R := ℚ) p cuts 2
    (by simp [cuts,threeIntervalCuts]) (by simp [cuts,threeIntervalCuts])
    (threeIntervalCuts_monotone s t hst)
  exact ⟨z,by simpa [Finset.sum_range_succ,cuts,threeIntervalCuts,singularPathEdge,periodEdge] using hz⟩

private theorem edgeRelation_boundary_of_contractible {D : TopCat.{0}} [ContractibleSpace D]
    (w : (C D).X 1) (hw : (C D).d 1 0 w = 0) :
    ∃ z : (C D).X 2, (C D).d 2 1 z = w := by
  let v : ChainRepresentatives.chainCycles (C D) 1 :=
    ⟨w,(ChainRepresentatives.mem_chainCycles_iff_succ (C D) 0 _).mpr hw⟩
  let : Subsingleton ((C D).homology 1) := ModuleCat.subsingleton_of_isZero
    (CubicalTriangulationComparison.isZero_continuousSingularHomology_of_contractible
      (ModuleCat.of ℚ ℚ) D 1 (by decide))
  exact (ChainRepresentatives.chainClass_eq_zero_iff_exists (C D) 1 v).mp (Subsingleton.elim _ _)

private theorem imageArcReplacement_boundary
    {D X : TopCat.{0}} [ContractibleSpace D] (u : D ⟶ X)
    (p q a : TopCat.I ⟶ D)
    (h₀ : (C D).d 1 0 (periodEdge (R := ℚ) q - periodEdge (R := ℚ) p -
      periodEdge (R := ℚ) a) = 0) :
    ∃ z : (C X).X 2, (C X).d 2 1 z =
      periodEdge (R := ℚ) (q ≫ u) - periodEdge (R := ℚ) (p ≫ u) -
      periodEdge (R := ℚ) (a ≫ u) := by
  obtain ⟨z,hz⟩ := edgeRelation_boundary_of_contractible _ h₀
  let U := singularScalarChainMap (R := ℚ) u
  have hU := (ConcreteCategory.congr_hom (U.comm 2 1) z).symm
  change U.f 1 ((C D).d 2 1 z) = (C X).d 2 1 (U.f 2 z) at hU
  rw [hz,map_sub,map_sub] at hU
  have he (r : TopCat.I ⟶ D) : U.f 1 (periodEdge (R := ℚ) r) =
      periodEdge (R := ℚ) (r ≫ u) := periodEdge_pushforward r u
  simp_rw [he] at hU
  exact ⟨_,hU.symm⟩

/-- Both cut circles can be used simultaneously in one actual closed
representative. Their orientations are those of the original interval
difference at its two endpoints. -/
theorem periodPathsDifference_replace_both_arcs
    {X D E : TopCat.{0}} [ContractibleSpace D] [ContractibleSpace E]
    (u : D ⟶ X) (v : E ⟶ X) (a c : TopCat.I ⟶ X)
    (h₀ : c 0 = a 0) (h₁ : c 1 = a 1)
    (a₀ a₁ c₀ c₁ : unitInterval) (ha : a₀ ≤ a₁) (hc : c₀ ≤ c₁)
    (r s g : TopCat.I ⟶ D) (r' s' g' : TopCat.I ⟶ E)
    (hr : affineTimePath 0 a₀ ≫ a = r ≫ u) (hs : affineTimePath 0 c₀ ≫ c = s ≫ u)
    (hr' : affineTimePath a₁ 1 ≫ a = r' ≫ v) (hs' : affineTimePath c₁ 1 ≫ c = s' ≫ v)
    (hStart : s 0 = r 0) (hEnd : s' 1 = r' 1)
    (hg₀ : g 0 = r 1) (hg₁ : g 1 = s 1)
    (hg₀' : g' 0 = s' 0) (hg₁' : g' 1 = r' 0) :
    ∃ z : ChainRepresentatives.chainCycles (C X) 1,
      z.val = periodEdge (R := ℚ) (affineTimePath c₀ c₁ ≫ c) -
        periodEdge (R := ℚ) (affineTimePath a₀ a₁ ≫ a) +
        periodEdge (R := ℚ) (g ≫ u) + periodEdge (R := ℚ) (g' ≫ v) ∧
      ChainRepresentatives.chainClass _ 1 z =
        ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c h₀ h₁) := by
  obtain ⟨xa,hXa⟩ := periodEdge_split_middle a a₀ a₁ ha
  obtain ⟨xc,hXc⟩ := periodEdge_split_middle c c₀ c₁ hc
  obtain ⟨z₀,hZ₀⟩ := imageArcReplacement_boundary u r s g (by
    rw [map_sub,map_sub,periodEdge_boundary,periodEdge_boundary,periodEdge_boundary,hStart,hg₀,hg₁]
    abel)
  obtain ⟨z₁,hZ₁⟩ := imageArcReplacement_boundary v r' s' g' (by
    rw [map_sub,map_sub,periodEdge_boundary,periodEdge_boundary,periodEdge_boundary,hEnd,hg₀',hg₁']
    abel)
  rw [← hr,← hs] at hZ₀
  rw [← hr',← hs'] at hZ₁
  let y := xc-xa-z₀-z₁
  let W := periodEdge (R := ℚ) (affineTimePath c₀ c₁ ≫ c) -
        periodEdge (R := ℚ) (affineTimePath a₀ a₁ ≫ a) +
        periodEdge (R := ℚ) (g ≫ u) + periodEdge (R := ℚ) (g' ≫ v)
  let w := periodPathsDifference (R := ℚ) a c h₀ h₁
  have hy : (C X).d 2 1 y = W - w.val := by
    dsimp only [y,W]
    rw [map_sub,map_sub,map_sub,hXa,hXc,hZ₀,hZ₁]
    change _ = _ - (periodEdge (R := ℚ) c-periodEdge (R := ℚ) a)
    abel
  have hW : (C X).d 1 0 W = 0 := by
    have hh := (ChainRepresentatives.mem_chainCycles_iff_succ (C X) 0 _).mp w.property
    have hD := ConcreteCategory.congr_hom ((C X).d_comp_d 2 1 0) y
    simp only [ConcreteCategory.comp_apply,ModuleCat.hom_zero,LinearMap.zero_apply] at hD
    rw [hy,map_sub,hh,sub_zero] at hD
    exact hD
  let z : ChainRepresentatives.chainCycles (C X) 1 :=
    ⟨W,(ChainRepresentatives.mem_chainCycles_iff_succ (C X) 0 _).mpr hW⟩
  exact ⟨z,rfl,(ChainRepresentatives.chainClass_eq_iff_exists (C X) 1 z w).mpr ⟨y,hy⟩⟩

/-- Both circles may be oriented outward in the two disks. The
terminal arc then has coefficient minus one in the closed chain. -/
theorem periodPathsDifference_replace_both_outward_arcs
    {X D E : TopCat.{0}} [ContractibleSpace D] [ContractibleSpace E]
    (u : D ⟶ X) (v : E ⟶ X) (a c : TopCat.I ⟶ X)
    (h₀ : c 0 = a 0) (h₁ : c 1 = a 1)
    (a₀ a₁ c₀ c₁ : unitInterval) (ha : a₀ ≤ a₁) (hc : c₀ ≤ c₁)
    (r s g : TopCat.I ⟶ D) (r' s' g' : TopCat.I ⟶ E)
    (hr : affineTimePath 0 a₀ ≫ a = r ≫ u) (hs : affineTimePath 0 c₀ ≫ c = s ≫ u)
    (hr' : affineTimePath a₁ 1 ≫ a = r' ≫ v) (hs' : affineTimePath c₁ 1 ≫ c = s' ≫ v)
    (hStart : s 0 = r 0) (hEnd : s' 1 = r' 1)
    (hg₀ : g 0 = r 1) (hg₁ : g 1 = s 1)
    (hg₀' : g' 0 = r' 0) (hg₁' : g' 1 = s' 0) :
    ∃ z : ChainRepresentatives.chainCycles (C X) 1,
      z.val = periodEdge (R := ℚ) (affineTimePath c₀ c₁ ≫ c) -
        periodEdge (R := ℚ) (affineTimePath a₀ a₁ ≫ a) +
        periodEdge (R := ℚ) (g ≫ u) - periodEdge (R := ℚ) (g' ≫ v) ∧
      ChainRepresentatives.chainClass _ 1 z =
        ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c h₀ h₁) := by
  obtain ⟨xa,hXa⟩ := periodEdge_split_middle a a₀ a₁ ha
  obtain ⟨xc,hXc⟩ := periodEdge_split_middle c c₀ c₁ hc
  obtain ⟨z₀,hZ₀⟩ := imageArcReplacement_boundary u r s g (by
    rw [map_sub,map_sub,periodEdge_boundary,periodEdge_boundary,periodEdge_boundary,hStart,hg₀,hg₁]
    abel)
  obtain ⟨z₁,hZ₁⟩ := imageArcReplacement_boundary v s' r' g' (by
    rw [map_sub,map_sub,periodEdge_boundary,periodEdge_boundary,periodEdge_boundary,hEnd,hg₀',hg₁']
    abel)
  rw [← hr,← hs] at hZ₀
  rw [← hr',← hs'] at hZ₁
  let y := xc-xa-z₀+z₁
  let W := periodEdge (R := ℚ) (affineTimePath c₀ c₁ ≫ c) -
        periodEdge (R := ℚ) (affineTimePath a₀ a₁ ≫ a) +
        periodEdge (R := ℚ) (g ≫ u) - periodEdge (R := ℚ) (g' ≫ v)
  let w := periodPathsDifference (R := ℚ) a c h₀ h₁
  have hy : (C X).d 2 1 y = W - w.val := by
    dsimp only [y,W]
    rw [map_add,map_sub,map_sub,hXa,hXc,hZ₀,hZ₁]
    change _ = _ - (periodEdge (R := ℚ) c-periodEdge (R := ℚ) a)
    abel
  have hW : (C X).d 1 0 W = 0 := by
    have hh := (ChainRepresentatives.mem_chainCycles_iff_succ (C X) 0 _).mp w.property
    have hD := ConcreteCategory.congr_hom ((C X).d_comp_d 2 1 0) y
    simp only [ConcreteCategory.comp_apply,ModuleCat.hom_zero,LinearMap.zero_apply] at hD
    rw [hy,map_sub,hh,sub_zero] at hD
    exact hD
  let z : ChainRepresentatives.chainCycles (C X) 1 :=
    ⟨W,(ChainRepresentatives.mem_chainCycles_iff_succ (C X) 0 _).mpr hW⟩
  exact ⟨z,rfl,(ChainRepresentatives.chainClass_eq_iff_exists (C X) 1 z w).mpr ⟨y,hy⟩⟩

/-- The two closed circle pieces give the sum of the only surviving
supported evaluations after clipping the original difference at both
ends. -/
theorem relativeHomologyEvaluation_two_arcs_of_two_tails
    {X : TopCat.{0}} (A : Set X)
    (a : relativeSingularCohomology (ModuleCat.of ℚ ℚ) X A 1)
    (p q g h : TopCat.I ⟶ X) (hp : ∀ t, p t ∈ A) (hq : ∀ t, q t ∈ A)
    (hg₀ : g 0 ∈ A) (hg₁ : g 1 ∈ A) (hh₀ : h 0 ∈ A) (hh₁ : h 1 ∈ A)
    (z : ChainRepresentatives.chainCycles (C X) 1)
    (hz : z.val = periodEdge (R := ℚ) p - periodEdge (R := ℚ) q +
      periodEdge (R := ℚ) g + periodEdge (R := ℚ) h) :
    Evaluation.singularEvaluation (ModuleCat.of ℚ ℚ) X 1
      (relativeCohomologyInclusion (ModuleCat.of ℚ ℚ) X A 1 a)
      (ChainRepresentatives.chainClass _ 1 z) =
    relativeHomologyEvaluation (ModuleCat.of ℚ ℚ) X A 1 a
      (ChainRepresentatives.chainClass _ 1 (relativePathCycle g hg₀ hg₁)) +
    relativeHomologyEvaluation (ModuleCat.of ℚ ℚ) X A 1 a
      (ChainRepresentatives.chainClass _ 1 (relativePathCycle h hh₀ hh₁)) := by
  let Q := ModuleCat.of ℚ ℚ
  obtain ⟨a₀,rfl⟩ :=
    Representatives.cochainClass_surjective (relativeSingularCochains Q X A) 1 a
  rw [← relativeHomologyEvaluation_projection,chainClass_naturality,relativeHomologyEvaluation_class_class,
    relativeHomologyEvaluation_class_class,relativeHomologyEvaluation_class_class]
  let φ := relativeDegreewiseChainDualEquiv Q X A 1 a₀.val
  let π := relativeScalarChainProjection ℚ X A
  change φ (π.f 1 z.val) = φ (π.f 1 (periodEdge (R := ℚ) g)) +
    φ (π.f 1 (periodEdge (R := ℚ) h))
  have hπ : π.f 1 z.val = π.f 1 (periodEdge (R := ℚ) g) +
      π.f 1 (periodEdge (R := ℚ) h) := by
    rw [hz,map_add,map_add,map_sub]
    change (relativeScalarChainProjection ℚ X A).f 1 (periodEdge (R := ℚ) p) -
      (relativeScalarChainProjection ℚ X A).f 1 (periodEdge (R := ℚ) q) + _ + _ = _
    rw [relativePeriodEdge_eq_zero p hp,relativePeriodEdge_eq_zero q hq,sub_zero,zero_add]
  rw [hπ,map_add]

/-- Evaluation keeps the minus sign of the outward terminal arc. -/
theorem relativeHomologyEvaluation_outward_arcs_of_two_tails
    {X : TopCat.{0}} (A : Set X)
    (a : relativeSingularCohomology (ModuleCat.of ℚ ℚ) X A 1)
    (p q g h : TopCat.I ⟶ X) (hp : ∀ t, p t ∈ A) (hq : ∀ t, q t ∈ A)
    (hg₀ : g 0 ∈ A) (hg₁ : g 1 ∈ A) (hh₀ : h 0 ∈ A) (hh₁ : h 1 ∈ A)
    (z : ChainRepresentatives.chainCycles (C X) 1)
    (hz : z.val = periodEdge (R := ℚ) p - periodEdge (R := ℚ) q +
      periodEdge (R := ℚ) g - periodEdge (R := ℚ) h) :
    Evaluation.singularEvaluation (ModuleCat.of ℚ ℚ) X 1
      (relativeCohomologyInclusion (ModuleCat.of ℚ ℚ) X A 1 a)
      (ChainRepresentatives.chainClass _ 1 z) =
    relativeHomologyEvaluation (ModuleCat.of ℚ ℚ) X A 1 a
      (ChainRepresentatives.chainClass _ 1 (relativePathCycle g hg₀ hg₁)) -
    relativeHomologyEvaluation (ModuleCat.of ℚ ℚ) X A 1 a
      (ChainRepresentatives.chainClass _ 1 (relativePathCycle h hh₀ hh₁)) := by
  let Q := ModuleCat.of ℚ ℚ
  obtain ⟨a₀,rfl⟩ :=
    Representatives.cochainClass_surjective (relativeSingularCochains Q X A) 1 a
  rw [← relativeHomologyEvaluation_projection,chainClass_naturality,relativeHomologyEvaluation_class_class,
    relativeHomologyEvaluation_class_class,relativeHomologyEvaluation_class_class]
  let φ := relativeDegreewiseChainDualEquiv Q X A 1 a₀.val
  let π := relativeScalarChainProjection ℚ X A
  change φ (π.f 1 z.val) = φ (π.f 1 (periodEdge (R := ℚ) g)) -
    φ (π.f 1 (periodEdge (R := ℚ) h))
  have hπ : π.f 1 z.val = π.f 1 (periodEdge (R := ℚ) g) -
      π.f 1 (periodEdge (R := ℚ) h) := by
    rw [hz,map_sub,map_add,map_sub]
    change (relativeScalarChainProjection ℚ X A).f 1 (periodEdge (R := ℚ) p) -
      (relativeScalarChainProjection ℚ X A).f 1 (periodEdge (R := ℚ) q) + _ - _ = _
    rw [relativePeriodEdge_eq_zero p hp,relativePeriodEdge_eq_zero q hq,sub_zero,zero_add]
  rw [hπ,map_sub]

#print axioms periodPathsDifference_replace_both_arcs
#print axioms periodPathsDifference_replace_both_outward_arcs
#print axioms relativeHomologyEvaluation_two_arcs_of_two_tails
#print axioms relativeHomologyEvaluation_outward_arcs_of_two_tails

end

end MumfordUpstream
