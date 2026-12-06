import Mumford.ComplexAnalyticPathAvoidance
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-! Complements of proper analytic subsets of connected complex manifolds. -/

namespace Mumford.AnalyticComplementPathConnected

open Set Filter Metric Topology
open scoped Topology

noncomputable section

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem dense_compl_of_local_equations [ConnectedSpace X] {Z : Set X}
    (hZ : Z ≠ univ)
    (loc : ∀ x : X, ∃ (e : OpenPartialHomeomorph X E) (_ : x ∈ e.source)
      (g : Set (E → ℂ)),
      (∀ f ∈ g, AnalyticOnNhd ℂ f e.target) ∧
        ∀ z ∈ e.target, e.symm z ∈ Z ↔ ∀ f ∈ g, f z = 0) :
    Dense Zᶜ := by
  apply interior_eq_empty_iff_dense_compl.mp
  by_contra h
  obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr h
  have hClosed : IsClosed (interior Z) := isOpen_compl_iff.mp
    (isOpen_iff_forall_mem_open.mpr fun x hx => by
      obtain ⟨e, hxE, g, hA, hEq⟩ := loc x
      obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hxE)
      let V := e.symm '' ball (e x) r
      have hOpen : IsOpen V := e.symm.isOpen_image_of_subset_source isOpen_ball hB
      have hxV : x ∈ V := ⟨e x, mem_ball_self hr, e.left_inv hxE⟩
      refine ⟨V, fun y hy hyZ => hx ?_, hOpen, hxV⟩
      obtain ⟨w, hw, rfl⟩ := hy
      have hsource : w ∈ e.target := hB hw
      have hConn : Convex ℝ (ball (e x) r) := convex_ball _ _
      have hZero (f : E → ℂ) (hf : f ∈ g) : EqOn f 0 (ball (e x) r) := by
        have hE : ∀ᶠ v in 𝓝 w, e.symm v ∈ interior Z :=
          ((e.symm.continuousAt hsource).eventually (isOpen_interior.mem_nhds hyZ))
        apply ((hA f hf).mono hB).eqOn_zero_of_preconnected_of_eventuallyEq_zero hConn.isPreconnected hw
        filter_upwards [hE, e.open_target.mem_nhds hsource] with v hv hvt
        exact (hEq v hvt).mp (interior_subset hv) f hf
      apply mem_interior_iff_mem_nhds.mpr
      apply mem_of_superset (hOpen.mem_nhds hxV)
      rintro _ ⟨z, hz, rfl⟩
      exact (hEq z (hB hz)).mpr fun f hf => hZero f hf hz)
  have hu : interior Z = univ := (show IsClopen (interior Z) from ⟨hClosed,isOpen_interior⟩).eq_univ ⟨a,ha⟩
  exact hZ (eq_univ_iff_forall.mpr fun x => interior_subset (hu ▸ mem_univ x))

private theorem exists_linearCombination_ne_zero {a b c d : ℂ} (ha : a ≠ 0) (hd : d ≠ 0) :
    ∃ t : ℂ, a + t * b ≠ 0 ∧ c + t * d ≠ 0 := by
  by_cases hc : c = 0
  · by_cases h₁ : a + b = 0
    · refine ⟨2, ?_, ?_⟩
      · intro h₂
        apply ha
        linear_combination 2 * h₁ - h₂
      · simp [hc, hd]
    · exact ⟨1, by simpa using h₁, by simp [hc, hd]⟩
  · exact ⟨0, by simpa using ha, by simpa using hc⟩

/-- A connected complex space covered by charts in a normed complex
vector space has path connected complement of a proper subset cut out
locally by analytic equations. -/
theorem isPathConnected_compl_of_local_equations [ConnectedSpace X] {Z : Set X} (hZ : Z ≠ univ)
    (loc : ∀ x : X, ∃ (e : OpenPartialHomeomorph X E) (_ : x ∈ e.source)
      (g : Set (E → ℂ)),
      (∀ f ∈ g, AnalyticOnNhd ℂ f e.target) ∧
        ∀ z ∈ e.target, e.symm z ∈ Z ↔ ∀ f ∈ g, f z = 0) :
    IsPathConnected Zᶜ := by
  apply Mumford.ComplexAnalyticPathAvoidance.isPathConnected_of_dense_local_paths
    (dense_compl_of_local_equations hZ loc)
  intro x
  obtain ⟨e, hxE, g, hA, hEq⟩ := loc x
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hxE)
  have hEight : 0 < r/8 := by positivity
  let V := e.symm '' ball (e x) (r/8)
  have hSmall : ball (e x) (r/8) ⊆ e.target := (ball_subset_ball (by linarith)).trans hB
  refine ⟨V, ⟨e x, mem_ball_self hEight, e.left_inv hxE⟩,
    e.symm.isOpen_image_of_subset_source isOpen_ball hSmall, ?_⟩
  rintro _ ⟨⟨y, hy, rfl⟩, hyZ⟩ _ ⟨⟨z, hz, rfl⟩, hzZ⟩
  have hNotY : ¬ ∀ f ∈ g, f y = 0 := fun h => hyZ ((hEq y (hSmall hy)).mpr h)
  have hNotZ : ¬ ∀ f ∈ g, f z = 0 := fun h => hzZ ((hEq z (hSmall hz)).mpr h)
  push Not at hNotY hNotZ
  obtain ⟨f₁, h₁g, h₁y⟩ := hNotY
  obtain ⟨f₂, h₂g, h₂z⟩ := hNotZ
  obtain ⟨t, hty, htz⟩ := exists_linearCombination_ne_zero
    (b := f₂ y) (c := f₁ z) h₁y h₂z
  let f (w : E) := f₁ w + t * f₂ w
  have hAnalytic : AnalyticOnNhd ℂ f (ball (e x) r) := fun w hw =>
    (hA f₁ h₁g w (hB hw)).add (analyticAt_const.mul (hA f₂ h₂g w (hB hw)))
  have hPath := Mumford.ComplexAnalyticPathAvoidance.joinedIn_nonvanishing_ball hr hAnalytic hy hz hty htz
  have hCont : ContinuousOn e.symm {w ∈ ball (e x) r | f w ≠ 0} :=
    e.symm.continuousOn.mono (fun w hw => hB hw.1)
  apply (hPath.map hCont).mono
  rintro w ⟨u, hu, rfl⟩ hw
  have hZero := (hEq u (hB hu.1)).mp hw
  exact hu.2 (by simp [f, hZero f₁ h₁g, hZero f₂ h₂g])

#print axioms isPathConnected_compl_of_local_equations

end

end Mumford.AnalyticComplementPathConnected
