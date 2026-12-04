import MumfordUpstream.CubicAmbientTopology
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.ProjectiveCountability
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.EMetricSpace.Paracompact

/-! # Separation and countability of the ambient projective bundle -/

namespace MumfordUpstream.CubicAmbientSeparation

open Set Topology TopologicalSpace
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open OAI.AlgebraicGeometry.ComplexPoints.Analytic

noncomputable section

private def zeroNeighborhood : Set Ambient := {p | ‖p.1‖ < 1}

private theorem zeroNeighborhood_open : IsOpen zeroNeighborhood :=
  isOpen_lt continuous_fst.norm continuous_const

private theorem overlap_eq (r : OverlapAmbient) :
    finiteAmbientInclusion (r.1.val, r.2) =
      infinityAmbientInclusion ((overlapTransition r).1.val, (overlapTransition r).2) :=
  (ambientOverlapChart_finite r).symm.trans (ambientOverlapChart_infinity r)

private theorem zeroNeighborhood_disjoint :
    Disjoint (finiteAmbientInclusion '' zeroNeighborhood) (infinityAmbientInclusion '' zeroNeighborhood) := by
  refine Set.disjoint_left.mpr ?_
  intro a
  rintro ⟨p, hp, hpa⟩ ⟨q, hq, hqa⟩
  let b : (finiteAmbientOpen ⊓ infinityAmbientOpen : Opens ambientTop) :=
    ⟨a, ⟨⟨p, hpa⟩, ⟨q, hqa⟩⟩⟩
  let r := ambientOverlapChart.symm b
  have hb : (ambientOverlapChart r : ambientTop) = a :=
    congrArg Subtype.val (ambientOverlapChart.apply_symm_apply b)
  have he₀ : (r.1.val, r.2) = p :=
    finiteAmbientInclusion_injective ((ambientOverlapChart_finite r).symm.trans hb |>.trans hpa.symm)
  have heInfinity : ((overlapTransition r).1.val, (overlapTransition r).2) = q :=
    infinityAmbientInclusion_injective ((ambientOverlapChart_infinity r).symm.trans hb |>.trans hqa.symm)
  have h₀ : ‖r.1.val‖ < 1 := by
    have hrp : r.1.val = p.1 := congrArg Prod.fst he₀
    rw [hrp]
    exact hp
  have hInfinity : ‖r.1.val⁻¹‖ < 1 := by
    change ‖(overlapTransition r).1.val‖ < 1
    have hrq : (overlapTransition r).1.val = q.1 := congrArg Prod.fst heInfinity
    rw [hrq]
    exact hq
  rw [norm_inv] at hInfinity
  exact (not_lt_of_ge ((one_le_inv₀ (norm_pos_iff.mpr r.1.property)).2 h₀.le)) hInfinity

private theorem disjoint_nhds_image {f : Ambient → CompactAmbient} (hf : IsOpenEmbedding f)
    {p q : Ambient} (hpq : f p ≠ f q) : Disjoint (𝓝 (f p)) (𝓝 (f q)) := by
  have h : Disjoint (𝓝 p) (𝓝 q) := disjoint_nhds_nhds.mpr ((ne_of_apply_ne f) hpq)
  rw [← hf.map_nhds_eq, ← hf.map_nhds_eq]
  exact (Filter.disjoint_map hf.injective).mpr h

private theorem disjoint_nhds_mixed {p q : Ambient}
    (hpq : finiteAmbientInclusion p ≠ infinityAmbientInclusion q) :
    Disjoint (𝓝 (finiteAmbientInclusion p)) (𝓝 (infinityAmbientInclusion q)) := by
  by_cases hp : p.1 = 0
  · by_cases hq : q.1 = 0
    · apply Filter.disjoint_of_disjoint_of_mem zeroNeighborhood_disjoint
      · apply (finiteAmbientInclusion_isOpenEmbedding.isOpenMap _ zeroNeighborhood_open).mem_nhds
        exact ⟨p, by simp [zeroNeighborhood, hp], rfl⟩
      · apply (infinityAmbientInclusion_isOpenEmbedding.isOpenMap _ zeroNeighborhood_open).mem_nhds
        exact ⟨q, by simp [zeroNeighborhood, hq], rfl⟩
    · let r : OverlapAmbient := overlapTransition (⟨q.1, hq⟩, q.2)
      have hr : finiteAmbientInclusion (r.1.val, r.2) = infinityAmbientInclusion q := by
        have h := overlap_eq r
        rw [show overlapTransition r = (⟨q.1, hq⟩, q.2) from overlapTransition_involutive _] at h
        exact h
      rw [← hr] at hpq ⊢
      exact disjoint_nhds_image finiteAmbientInclusion_isOpenEmbedding hpq
  · let r : OverlapAmbient := (⟨p.1, hp⟩, p.2)
    have hr : finiteAmbientInclusion p =
        infinityAmbientInclusion ((overlapTransition r).1.val, (overlapTransition r).2) := overlap_eq r
    rw [hr] at hpq ⊢
    exact disjoint_nhds_image infinityAmbientInclusion_isOpenEmbedding hpq

/-- The endpoints of the two base charts have disjoint small-coordinate neighborhoods.
All remaining pairs can be separated in a single Hausdorff chart. -/
theorem compactAmbient_t2Space : T2Space CompactAmbient := by
  apply t2Space_iff_disjoint_nhds.mpr
  intro x y hxy
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      rcases x with x | x <;> rcases y with y | y
      · exact disjoint_nhds_image finiteAmbientInclusion_isOpenEmbedding hxy
      · exact disjoint_nhds_mixed hxy
      · exact (disjoint_nhds_mixed hxy.symm).symm
      · exact disjoint_nhds_image infinityAmbientInclusion_isOpenEmbedding hxy

/-- The actual projective bundle is metrizable. -/
theorem compactAmbient_metrizableSpace : MetrizableSpace CompactAmbient := by
  let := compactAmbient_t2Space
  let := compactAmbient_compactSpace
  let : SecondCountableTopology ProjectiveFibre := ProjectiveCountability.complexProjectiveSpace_secondCountable 4
  let π : Ambient ⊕ Ambient → CompactAmbient := Quotient.mk _
  have hOpen : IsOpenMap π := by
    intro U hU
    have hEq : π '' U =
        finiteAmbientInclusion '' (Sum.inl ⁻¹' U) ∪ infinityAmbientInclusion '' (Sum.inr ⁻¹' U) := by
      ext a
      constructor
      · rintro ⟨p, hp, rfl⟩
        rcases p with p | p
        · exact Or.inl ⟨p, hp, rfl⟩
        · exact Or.inr ⟨p, hp, rfl⟩
      · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
        · exact ⟨Sum.inl p, hp, rfl⟩
        · exact ⟨Sum.inr p, hp, rfl⟩
    rw [hEq]
    exact (finiteAmbientInclusion_isOpenEmbedding.isOpenMap _ (hU.preimage continuous_inl)).union
      (infinityAmbientInclusion_isOpenEmbedding.isOpenMap _ (hU.preimage continuous_inr))
  let : SecondCountableTopology CompactAmbient := Quotient.secondCountableTopology hOpen
  infer_instance

/-- Each open in the ambient projective bundle is paracompact. -/
theorem compactAmbient_open_paracompact (V : Opens ambientTop) : ParacompactSpace V := by
  let : MetrizableSpace ambientTop := compactAmbient_metrizableSpace
  let : MetricSpace V := metrizableSpaceMetric V
  infer_instance

end

end MumfordUpstream.CubicAmbientSeparation
