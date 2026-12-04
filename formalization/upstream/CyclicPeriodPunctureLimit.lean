import MumfordUpstream.CyclicPeriodFiniteBranchPath
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Separation.Regular

/-! # Limits at missing points of the cyclic covering -/

namespace Mumford.CyclicPeriodField

open Filter Metric Set Topology TopologicalSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

/-- A connected neighbourhood basis and a finite cluster set determine
a unique limit in a compact Hausdorff space. -/
theorem existsUnique_limit_of_connected_basis_of_finite_cluster
    {A X ι : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {l : Filter A} [NeBot l]
    {P : ι → Prop} {s : ι → Set A} (basis : l.HasBasis P s)
    {f : A → X} (hKF : {x | MapClusterPt x l f}.Finite)
    (hConnected : ∀ i, P i → IsPreconnected (f '' s i)) :
    ∃! x : X, Tendsto f l (𝓝 x) := by
  let K : Set X := {x | MapClusterPt x l f}
  obtain ⟨x, hx⟩ := exists_clusterPt_of_compactSpace (map f l)
  have hxK : x ∈ K := hx
  have huniq (y : X) (hy : y ∈ K) : y = x := by
    by_contra hne
    have hD : Disjoint ({x} : Set X) (K \ {x}) := disjoint_sdiff_right
    obtain ⟨U, V, hU, hV, hxU, hKV, hUV⟩ := normal_separation isClosed_singleton hKF.sdiff.isClosed hD
    have hx' : x ∈ U := hxU (mem_singleton x)
    have hy' : y ∈ V := hKV ⟨hy, fun h => hne (mem_singleton_iff.mp h)⟩
    have hCover : K ⊆ U ∪ V := by
      intro z hz
      by_cases h : z = x
      · exact Or.inl (h ▸ hx')
      · exact Or.inr (hKV ⟨hz, fun h' => h (mem_singleton_iff.mp h')⟩)
    have ht : Tendsto f l (𝓝ˢ K) := isCompact_univ.tendsto_nhdsSet_of_mapClusterPt
      (Eventually.of_forall fun _ => mem_univ _) (fun _ _ hc => hc)
    have he : f ⁻¹' (U ∪ V) ∈ l := ht (mem_nhdsSet_iff_exists.mpr
      ⟨U ∪ V, hU.union hV, hCover, subset_rfl⟩)
    obtain ⟨i, hi, hS⟩ := basis.mem_iff.mp he
    have hB : ∀ᶠ a in l, a ∈ s i := basis.mem_of_mem hi
    rcases (hConnected i hi).subset_or_subset hU hV hUV (image_subset_iff.mpr hS) with hLeft | hRight
    · obtain ⟨a, ha, ha'⟩ := ((show MapClusterPt y l f from hy).frequently
        (hV.mem_nhds hy')).and_eventually hB |>.exists
      exact Set.disjoint_left.mp hUV (hLeft (mem_image_of_mem f ha')) ha
    · obtain ⟨a, ha, ha'⟩ := ((show MapClusterPt x l f from hxK).frequently
        (hU.mem_nhds hx')).and_eventually hB |>.exists
      exact Set.disjoint_left.mp hUV ha (hRight (mem_image_of_mem f ha'))
  have hfx : Tendsto f l (𝓝 x) := tendsto_nhds_of_unique_mapClusterPt huniq
  exact ⟨x, hfx, fun y hy => tendsto_nhds_unique hy hfx⟩

/-- An approach through connected neighbourhoods has a unique limit in a
compact Hausdorff space if the projected limit has a finite fibre. -/
theorem existsUnique_limit_of_connected_basis_of_finite_fiber
    {A X Y ι : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] {l : Filter A} [NeBot l]
    {P : ι → Prop} {s : ι → Set A} (basis : l.HasBasis P s)
    {f : A → X} {q : X → Y} (hq : Continuous q) {b : Y}
    (hlim : Tendsto (q ∘ f) l (𝓝 b)) (hfin : (q ⁻¹' {b}).Finite)
    (hConnected : ∀ i, P i → IsPreconnected (f '' s i)) :
    ∃! x : X, q x = b ∧ Tendsto f l (𝓝 x) := by
  have hK : {x | MapClusterPt x l f} ⊆ q ⁻¹' {b} := by
    intro x hx
    change MapClusterPt x l f at hx
    exact mem_singleton_iff.mpr (eq_of_nhds_neBot
      ((hx.continuousAt_comp hq.continuousAt).clusterPt.mono hlim).neBot)
  obtain ⟨x, hx, hu⟩ :=
    existsUnique_limit_of_connected_basis_of_finite_cluster basis (hfin.subset hK) hConnected
  exact ⟨x, ⟨tendsto_nhds_unique (hq.continuousAt.tendsto.comp hx) hlim, hx⟩,
    fun y hy => hu y hy.2⟩

/-- Punctured balls in the complex coordinate are path-connected. -/
theorem finitePuncturedDisk_isPathConnected {r : ℝ} (hr : 0 < r) :
    IsPathConnected (finitePuncturedDisk r : Set ℂ) := by
  have hRank : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  let e := OpenPartialHomeomorph.univBall (0 : ℂ) r
  have hs : e.source = univ := OpenPartialHomeomorph.univBall_source 0 r
  have ht : e.target = ball 0 r := OpenPartialHomeomorph.univBall_target 0 hr
  have he₀ : e 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero 0 r
  have he : e '' ({0}ᶜ : Set ℂ) = (finitePuncturedDisk r : Set ℂ) := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw' : w ∈ e.source := hs ▸ mem_univ w
      have h₀ : (0 : ℂ) ∈ e.source := hs ▸ mem_univ 0
      refine ⟨ht ▸ e.map_source hw', ?_⟩
      intro h
      exact hw (mem_singleton_iff.mpr (e.injOn hw' h₀ ((mem_singleton_iff.mp h).trans he₀.symm)))
    · rintro ⟨hz, hz'⟩
      have hzT : z ∈ e.target := ht ▸ hz
      refine ⟨e.symm z, ?_, e.right_inv hzT⟩
      intro h
      exact hz' (mem_singleton_iff.mpr ((e.right_inv hzT).symm.trans
        ((congrArg e (mem_singleton_iff.mp h)).trans he₀)))
  rw [← he]
  exact (isPathConnected_compl_singleton_of_one_lt_rank hRank 0).image
    (OpenPartialHomeomorph.continuous_univBall 0 r)

#print axioms existsUnique_limit_of_connected_basis_of_finite_fiber
#print axioms existsUnique_limit_of_connected_basis_of_finite_cluster
#print axioms finitePuncturedDisk_isPathConnected

end

end Mumford.CyclicPeriodField
