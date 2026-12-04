import MumfordUpstream.CurveConstantExtension
import Mumford.ThomOpenBases

/-! # The compact H¹ image after finitely many punctures of a complex curve -/

namespace MumfordUpstream.CurveFinitePunctures

open CategoryTheory Limits Opposite TopologicalSpace Set Metric
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open Mumford.CurveConstantExtension Mumford.ThomOpenBases

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

private theorem puncturedBallAt
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (hdim : 1 < Module.rank ℝ E)
    (c : E) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (ball c r \ {c}) := by
  have ht (z : E) : z + c ∈ ball c r ↔ z ∈ ball 0 r := by
    simp [Metric.mem_ball, dist_eq_norm]
  have him : (fun z : E => z + c) '' (ball 0 r \ {0}) = ball c r \ {c} := by
    ext z
    constructor
    · rintro ⟨y, ⟨hy, hy0⟩, rfl⟩
      exact ⟨(ht y).2 hy, by simpa using hy0⟩
    · rintro ⟨hz, hzc⟩
      refine ⟨z - c, ⟨(ht (z - c)).1 (by simpa using hz), ?_⟩, sub_add_cancel _ _⟩
      simpa [sub_eq_zero] using hzc
  rw [← him]
  exact (puncturedBall_isPathConnected hdim hr).image (continuous_id.add continuous_const)

private theorem preimagePathConnected {X : TopCat.{0}} (U W : Opens X)
    (h : IsPathConnected ((W : Set X) ∩ (U : Set X))) :
    PathConnectedSpace ((Opens.map U.inclusion').obj W) := by
  let K : Set U := Subtype.val ⁻¹' (W : Set X)
  change PathConnectedSpace K
  apply (isPathConnected_iff_pathConnectedSpace (F := K)).mp
  have h' := h.preimage_coe (U := (U : Set X)) inter_subset_right
  have he : (Subtype.val ⁻¹' ((W : Set X) ∩ (U : Set X)) : Set U) = K := by
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, x.property⟩⟩
  exact he ▸ h'

private theorem existsChartedPuncturedNeighborhood {X : TopCat.{0}}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    (hE : 1 < Module.rank ℝ E)
    (x : X) (V : Opens X) (hx : x ∈ V) :
    ∃ W : Opens X, x ∈ W ∧ W ≤ V ∧ IsPathConnected (W : Set X) ∧
      IsPathConnected ((W : Set X) \ {x}) := by
  let c := chartAt E x
  have hxc : x ∈ c.source := mem_chart_source E x
  let K : Set X := (V : Set X) ∩ c.source
  have hK : IsOpen K := V.isOpen.inter c.open_source
  have hcK : IsOpen (c '' K) := c.isOpen_image_of_subset_source hK inter_subset_right
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hcK (c x) ⟨x, ⟨hx, hxc⟩, rfl⟩
  let B := Metric.ball (c x) ε
  have hB : B ⊆ c.symm.source := fun u hu => by
    obtain ⟨z, hz, rfl⟩ := hsub hu
    exact c.map_source hz.2
  let W : Opens X := ⟨c.symm '' B, c.symm.isOpen_image_of_subset_source Metric.isOpen_ball hB⟩
  refine ⟨W, ⟨c x, Metric.mem_ball_self hε, c.left_inv hxc⟩, ?_, ?_, ?_⟩
  · rintro y ⟨u, hu, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hsub hu
    rw [c.left_inv hz.2]
    exact hz.1
  · exact (isPathConnected_ball hε).image' (c.symm.continuousOn.mono hB)
  · have he : c.symm '' (B \ {c x}) = (W : Set X) \ {x} := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨⟨u, hu.1, rfl⟩, ?_⟩
        intro h
        exact hu.2 ((c.right_inv (hB hu.1)).symm.trans (congrArg c h))
      · rintro ⟨⟨u, hu, rfl⟩, hy⟩
        refine ⟨u, ⟨hu, ?_⟩, rfl⟩
        intro h
        exact hy ((congrArg c.symm (mem_singleton_iff.mp h)).trans (c.left_inv hxc))
    rw [← he]
    exact (puncturedBallAt hE (c x) hε).image' (c.symm.continuousOn.mono (sdiff_subset.trans hB))

/-- Finite punctures in a charted manifold of real dimension at least two
have nonempty connected intersections with sufficiently small neighborhoods. -/
theorem finitePunctures_hasConnectedPreimageBasis_of_rank {X : TopCat.{0}} [T1Space X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    (hE : 1 < Module.rank ℝ E)
    (Z : Set X) (hZ : Z.Finite) :
    HasConnectedPreimageBasis (⟨Zᶜ, hZ.isClosed.isOpen_compl⟩ : Opens X).inclusion' := by
  let U : Opens X := ⟨Zᶜ, hZ.isClosed.isOpen_compl⟩
  intro x V hxV
  by_cases hx : x ∈ Z
  · let V₀ : Opens X := ⟨(V : Set X) \ (Z \ {x}), V.isOpen.sdiff (hZ.sdiff).isClosed⟩
    have hxV₀ : x ∈ V₀ := ⟨hxV, fun h => h.2 rfl⟩
    obtain ⟨W, hxW, hW, hWP, hp⟩ := existsChartedPuncturedNeighborhood hE x V₀ hxV₀
    have he : (W : Set X) \ {x} = (W : Set X) ∩ (U : Set X) := by
      ext y
      refine ⟨fun hy => ⟨hy.1, fun hyZ => (hW hy.1).2 ⟨hyZ, hy.2⟩⟩, ?_⟩
      rintro ⟨hyW, hyU⟩
      exact ⟨hyW, fun hyx => hyU ((mem_singleton_iff.mp hyx).symm ▸ hx)⟩
    let : PathConnectedSpace W := (isPathConnected_iff_pathConnectedSpace).mp hWP
    let : PathConnectedSpace ((Opens.map U.inclusion').obj W) := preimagePathConnected U W (he ▸ hp)
    exact ⟨W, hxW, hW.trans sdiff_subset, inferInstance, inferInstance, inferInstance⟩
  · obtain ⟨W, hxW, hW, hWV⟩ := charted_contractibleOpenBasis (E := E) x (V ⊓ U) ⟨hxV, hx⟩
    let : ContractibleSpace W := hW
    have he : (W : Set X) ∩ (U : Set X) = (W : Set X) := Set.inter_eq_left.mpr (hWV.trans inf_le_right)
    have hp : IsPathConnected (W : Set X) := (isPathConnected_iff_pathConnectedSpace).mpr inferInstance
    let : PathConnectedSpace ((Opens.map U.inclusion').obj W) := preimagePathConnected U W (he.symm ▸ hp)
    exact ⟨W, hxW, hWV.trans inf_le_left, inferInstance, inferInstance, inferInstance⟩

/-- Finite punctures in a complex curve meet the connected neighborhood
condition for extension of the rational constants. -/
theorem finitePunctures_hasConnectedPreimageBasis {X : TopCat.{0}} [ChartedSpace ℂ X] [T1Space X]
    (Z : Set X) (hZ : Z.Finite) :
    HasConnectedPreimageBasis (⟨Zᶜ, hZ.isClosed.isOpen_compl⟩ : Opens X).inclusion' := by
  apply finitePunctures_hasConnectedPreimageBasis_of_rank (E := ℂ) _ Z hZ
  rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
  norm_num

/-- On the actual complement of a finite set in a complex curve, the
compact restriction image is exactly the point-boundary kernel. -/
theorem finitePunctures_compactImage {X : TopCat.{0}} [ChartedSpace ℂ X] [T1Space X]
    {ι : Type} [Finite ι] (p : ι → X) :
    let U : Opens X := ⟨(range p)ᶜ, (Set.finite_range p).isClosed.isOpen_compl⟩
    (restrictCohomology U.inclusion' U.isOpenEmbedding 1).hom.range =
      (Mumford.CurveCompactImage.punctureBoundary U.inclusion' U.isOpenEmbedding p).ker := by
  let U : Opens X := ⟨(range p)ᶜ, (Set.finite_range p).isClosed.isOpen_compl⟩
  have hp : ∀ x, x ∉ range p → x ∈ range U.inclusion' := fun x hx => ⟨⟨x, hx⟩, rfl⟩
  exact compactRestriction_range_eq_punctureKernel U.inclusion' U.isOpenEmbedding p hp
    (finitePunctures_hasConnectedPreimageBasis (range p) (Set.finite_range p))

#print axioms finitePunctures_hasConnectedPreimageBasis
#print axioms finitePunctures_compactImage

end

end MumfordUpstream.CurveFinitePunctures
