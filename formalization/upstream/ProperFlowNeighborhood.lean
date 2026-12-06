import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Instances.Complex

/-! Properness enlarges an open neighborhood of one compact fibre to
a whole inverse image of a parameter neighborhood. -/

namespace Mumford.Cubic

open Set Filter
open scoped Topology

/-- A proper map has a saturated neighborhood of a fibre in every open
set that contains that fibre. -/
theorem properMap_exists_preimage_subset {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]
    (f : X → S) (hProper : IsProperMap f) (s : S) {U : Set X} (hU : IsOpen U)
    (hs : f ⁻¹' {s} ⊆ U) :
    ∃ V : Set S, IsOpen V ∧ s ∈ V ∧ f ⁻¹' V ⊆ U := by
  refine ⟨(f '' Uᶜ)ᶜ,(hProper.isClosedMap _ hU.isClosed_compl).isOpen_compl,?_,?_⟩
  · rintro ⟨x,hx,hxs⟩
    exact hx (hs hxs)
  · intro x hx
    by_contra h
    exact hx ⟨x,h,rfl⟩

/-- Both coordinate displacements between two points in a sufficiently
small complex rectangle have magnitude smaller than the chosen time. -/
theorem exists_small_complexRectangle {s : ℂ} {V : Set ℂ} (hV : IsOpen V) (hs : s ∈ V)
    {T : ℝ} (hT : 0 < T) :
    ∃ δ : ℝ, 0 < δ ∧ 2 * δ < T ∧
      {z : ℂ | z.re ∈ Ioo (s.re-δ) (s.re+δ) ∧ z.im ∈ Ioo (s.im-δ) (s.im+δ)} ⊆ V := by
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hs)
  let δ := min (r / 4) (T / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδr : δ ≤ r / 4 := min_le_left _ _
  have hδT : δ ≤ T / 4 := min_le_right _ _
  refine ⟨δ,hδ,by linarith,fun z hz => hr' ?_⟩
  have hx : |z.re - s.re| < δ := abs_lt.mpr ⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩
  have hy : |z.im - s.im| < δ := abs_lt.mpr ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩
  rw [Metric.mem_ball,dist_eq_norm]
  calc
    ‖z-s‖ ≤ |(z-s).re| + |(z-s).im| := Complex.norm_le_abs_re_add_abs_im _
    _ < r := by simp only [Complex.sub_re,Complex.sub_im]; linarith

#print axioms properMap_exists_preimage_subset
#print axioms exists_small_complexRectangle

end Mumford.Cubic
