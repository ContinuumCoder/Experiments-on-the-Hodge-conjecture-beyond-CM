import OAI.AlgebraicTopology.Duality.Poincare.CompactSupportExcision
import OAI.AlgebraicTopology.Duality.Poincare.RelativeUniversalCoefficient
import OAI.AlgebraicTopology.Duality.Poincare.SupportCohomologyMayerVietoris
import OAI.AlgebraicGeometry.CycleClass.Geometric.HomologyZeroNaturality
import OAI.AlgebraicTopology.Cohomology.Singular.CubicalTriangulationComparison
import Mumford.ThomOpenBases

/-! Removing finitely many points from a manifold of real dimension
at least two gives an injection on its actual rational first cohomology. -/

namespace MumfordUpstream.CurvePunctureBettiInjectivity

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set Metric
open OAI.AlgebraicGeometry.CycleClass.Geometric
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Duality.Poincare
open OAI.AlgebraicTopology.Duality.Poincare.SupportCohomologyMayerVietoris
open Mumford.ThomOpenBases

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev S (X : TopCat.{0}) (K : Set X) (n : ℕ) := relativeSingularCohomology Q X Kᶜ n

private theorem integralH0Map_isIso {X Y : TopCat.{0}}
    [PathConnectedSpace X] [PathConnectedSpace Y] (f : X ⟶ Y) :
    IsIso (RelativeHomologyExact.Cycles.integralSingularHomologyMap f 0) := by
  let g := RelativeHomologyExact.Cycles.integralSingularHomologyMap f 0
  let : IsIso (g ≫ Y.singularHomology₀ε Z) := by
    dsimp only [g]
    rw [HomologyZeroNaturality.Cycles.integralSingularH0_augmentation_naturality]
    infer_instance
  exact IsIso.of_isIso_comp_right g (Y.singularHomology₀ε Z)

private theorem relativeH1_of_contractible (X : TopCat.{0}) (A : Set X)
    [ContractibleSpace X] [PathConnectedSpace A] :
    IsZero (relativeSingularCohomology Q X A 1) := by
  let f := LocalHomology.Cycles.subspaceInclusion X A
  have : IsIso (RelativeHomologyExact.Cycles.subspaceHomologyInclusion X A 0) :=
    integralH0Map_isIso f
  have h := RelativeHomologyExact.Cycles.relativeHomologyBoundary_inclusion X A 0
  have hδ : RelativeHomologyExact.Cycles.relativeHomologyBoundary X A 0 = 0 := by
    apply (cancel_mono (RelativeHomologyExact.Cycles.subspaceHomologyInclusion X A 0)).mp
    exact h.trans (by simp)
  have hH := CubicalTriangulationComparison.isZero_continuousSingularHomology_of_contractible Z X 1 (by decide)
  have hq : RelativeHomologyExact.Cycles.relativeHomologyProjection X A 1 = 0 := hH.eq_of_src _ _
  exact RelativeUniversalCoefficient.relativeRationalCohomology_isZero_of_homology_isZero X A 1
    ((RelativeHomologyExact.Cycles.relativeHomology_exact_relative X A 0).isZero_X₂ hq hδ)

private theorem noSupport_isZero (X : TopCat.{0}) (n : ℕ) : IsZero (S X ∅ (n+1)) := by
  let e : TopCat.of (univ : Set X) ≅ X := TopCat.isoOfHomeo (Homeomorph.Set.univ X)
  have hE : LocalHomology.Cycles.subspaceInclusion X univ = e.hom := rfl
  have hI (k : ℕ) : IsIso (RelativeHomologyExact.Cycles.subspaceHomologyInclusion X univ k) := by
    change IsIso (RelativeHomologyExact.Cycles.integralSingularHomologyMap (LocalHomology.Cycles.subspaceInclusion X univ) k)
    rw [hE]
    infer_instance
  let : IsIso (RelativeHomologyExact.Cycles.subspaceHomologyInclusion X univ n) := hI n
  let : IsIso (RelativeHomologyExact.Cycles.subspaceHomologyInclusion X univ (n+1)) := hI (n+1)
  have hp : RelativeHomologyExact.Cycles.relativeHomologyProjection X univ (n+1) = 0 :=
    zero_of_epi_comp (RelativeHomologyExact.Cycles.subspaceHomologyInclusion X univ (n+1))
      (RelativeHomologyExact.Cycles.subspaceHomologyInclusion_projection X univ (n+1))
  have hδ : RelativeHomologyExact.Cycles.relativeHomologyBoundary X univ n = 0 := by
    apply (cancel_mono (RelativeHomologyExact.Cycles.subspaceHomologyInclusion X univ n)).mp
    rw [RelativeHomologyExact.Cycles.relativeHomologyBoundary_inclusion,zero_comp]
  change IsZero (relativeSingularCohomology Q X (∅ : Set X)ᶜ (n+1))
  rw [compl_empty]
  exact RelativeUniversalCoefficient.relativeRationalCohomology_isZero_of_homology_isZero X univ (n+1)
    ((RelativeHomologyExact.Cycles.relativeHomology_exact_relative X univ n).isZero_X₂ hp hδ)

private theorem realPuncturedBall {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : 1 < Module.rank ℝ E) (c : E) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (ball c r \ {c}) := by
  have ht (z : E) : z + c ∈ ball c r ↔ z ∈ ball 0 r := by
    simp [Metric.mem_ball,dist_eq_norm]
  have him : (fun z : E => z + c) '' (ball 0 r \ {0}) = ball c r \ {c} := by
    ext z
    constructor
    · rintro ⟨y, ⟨hy,hy0⟩,rfl⟩
      exact ⟨(ht y).2 hy, by simpa using hy0⟩
    · rintro ⟨hz,hzc⟩
      refine ⟨z-c,⟨(ht (z-c)).1 (by simpa using hz),?_⟩,sub_add_cancel _ _⟩
      simpa [sub_eq_zero] using hzc
  rw [← him]
  exact (puncturedBall_isPathConnected hE hr).image (continuous_id.add continuous_const)

private theorem singletonSupportH1_isZero {X : TopCat.{0}} [T2Space X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    (hE : 1 < Module.rank ℝ E) (x : X) : IsZero (S X {x} 1) := by
  let c := chartAt E x
  have hxc : x ∈ c.source := mem_chart_source E x
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp c.open_target (c x) (c.map_source hxc)
  let B := Metric.ball (c x) r
  let V : Set X := c.symm '' B
  have hV : IsOpen V := c.symm.isOpen_image_of_subset_source Metric.isOpen_ball hBall
  have hx : x ∈ V := ⟨c x,Metric.mem_ball_self hr,c.left_inv hxc⟩
  let K : Set X := {x}
  let A : Set V := (LocalHomology.Cycles.subspaceInclusion X V) ⁻¹' Kᶜ
  have hVS : V ⊆ c.source := by
    rintro _ ⟨u,hu,rfl⟩
    exact c.map_target (hBall hu)
  have hvc (z : V) : c z.val ∈ B := by
    obtain ⟨u,hu,hzu⟩ := z.property
    rw [← hzu,c.right_inv (hBall hu)]
    exact hu
  let e : B ≃ₜ V :=
    { toFun := fun z => ⟨c.symm z.val,⟨z.val,z.property,rfl⟩⟩
      invFun := fun z => ⟨c z.val,hvc z⟩
      left_inv := fun z => Subtype.ext (c.right_inv (hBall z.property))
      right_inv := fun z => Subtype.ext (c.left_inv (hVS z.property))
      continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp
        (c.symm.continuousOn.mono hBall)).subtype_mk _
      continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp
        (c.continuousOn.mono hVS)).subtype_mk _ }
  let : ContractibleSpace B := (convex_ball (c x) r).contractibleSpace ⟨c x,Metric.mem_ball_self hr⟩
  let : ContractibleSpace V := e.symm.contractibleSpace
  have hImg : c.symm '' (B \ {c x}) = V \ {x} := by
    ext y
    constructor
    · rintro ⟨u,hu,rfl⟩
      refine ⟨⟨u,hu.1,rfl⟩,?_⟩
      intro h
      exact hu.2 ((c.right_inv (hBall hu.1)).symm.trans (congrArg c h))
    · rintro ⟨⟨u,hu,rfl⟩,hy⟩
      refine ⟨u,⟨hu,?_⟩,rfl⟩
      intro h
      exact hy ((congrArg c.symm (mem_singleton_iff.mp h)).trans (c.left_inv hxc))
  have hP : IsPathConnected (V \ {x}) := by
    rw [← hImg]
    exact (realPuncturedBall hE (c x) hr).image' (c.symm.continuousOn.mono (sdiff_subset.trans hBall))
  have hA : (Subtype.val ⁻¹' (V \ {x}) : Set V) = A := by
    ext w
    exact ⟨fun hw => hw.2, fun hw => ⟨w.property,hw⟩⟩
  let : PathConnectedSpace A := isPathConnected_iff_pathConnectedSpace.mp
    (hA ▸ hP.preimage_coe (U := V) sdiff_subset)
  exact (relativeH1_of_contractible (TopCat.of V) A).of_iso
    (CompactSupportExcision.compactSupportExcisionCohomologyIso X V K isCompact_singleton hV
      (singleton_subset_iff.mpr hx) 1)

/-- The actual support complement of a finite set has zero rational
relative cohomology in degree one. -/
theorem finiteSupportH1_isZero {X : TopCat.{0}} [T2Space X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    (hE : 1 < Module.rank ℝ E) (K : Set X) (hK : K.Finite) : IsZero (S X K 1) := by
  induction K, hK using Set.Finite.induction_on with
  | empty => exact noSupport_isZero X 0
  | @insert x T hTx hT ih =>
    let V : Set X := {x}
    have hI : V ∩ T = ∅ := by simpa [V] using hTx
    have hZ := singletonSupportH1_isZero hE x
    let B := supportCohomologyMayerVietorisBoundary X V T isClosed_singleton hT.isClosed 1
    let f := supportCohomologyMayerVietorisSecond X V T 1
    have hB : B = 0 := (show IsZero (S X (V ∩ T) 2) by rw [hI]; exact noSupport_isZero X 1).eq_of_tgt _ _
    have hF : f = 0 := by
      apply biprod.hom_ext'
      · exact hZ.eq_of_src _ _
      · exact ih.eq_of_src _ _
    have h := supportCohomologyMayerVietoris_range_second X V T isClosed_singleton hT.isClosed 1
    change f.hom.range = B.hom.ker at h
    rw [hF,hB,ModuleCat.hom_zero,ModuleCat.hom_zero,LinearMap.range_zero,LinearMap.ker_zero] at h
    rw [← singleton_union]
    exact ModuleCat.isZero_iff_subsingleton.mpr ⟨fun a b => by
      have ha : a ∈ (⊥ : Submodule ℚ (S X (V ∪ T) 1)) := h.symm ▸ Submodule.mem_top
      have hb : b ∈ (⊥ : Submodule ℚ (S X (V ∪ T) 1)) := h.symm ▸ Submodule.mem_top
      have ha₀ : a = 0 := by simpa only [Submodule.mem_bot] using ha
      have hb₀ : b = 0 := by simpa only [Submodule.mem_bot] using hb
      exact ha₀.trans hb₀.symm⟩

/-- The actual restriction in rational singular cohomology is injective. -/
theorem finitePuncture_H1_restrict_injective {X : TopCat.{0}} [T2Space X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    (hE : 1 < Module.rank ℝ E) (K : Set X) (hK : K.Finite) :
    Function.Injective (subspaceCohomologyRestriction Q X Kᶜ 1) := by
  have h := relativeCohomology_range_inclusion Q X Kᶜ 1
  have hz : relativeCohomologyInclusion Q X Kᶜ 1 = 0 := (finiteSupportH1_isZero hE K hK).eq_of_src _ _
  rw [hz,ModuleCat.hom_zero,LinearMap.range_zero] at h
  exact LinearMap.ker_eq_bot.mp h.symm

#print axioms finiteSupportH1_isZero
#print axioms finitePuncture_H1_restrict_injective

end

end MumfordUpstream.CurvePunctureBettiInjectivity
