import Mumford.ComplexOpenAvoidFinite
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions

/-! Local paths in the complement of analytic equations. A complex
line through the endpoints reduces avoidance to finitely many zeros
of a one-variable analytic function on a compact subdisc. -/

namespace Mumford.ComplexAnalyticPathAvoidance

open Filter Metric Set
open scoped Topology

noncomputable section

theorem joinedIn_nonvanishing_subdisc {z : ℂ} {r R : ℝ} {f : ℂ → ℂ}
    (hR : r < R) (hf : AnalyticOnNhd ℂ f (ball z R)) {x y : ℂ}
    (hx : x ∈ ball z r) (hy : y ∈ ball z r) (hfx : f x ≠ 0) (hfy : f y ≠ 0) :
    JoinedIn {w ∈ ball z r | f w ≠ 0} x y := by
  let V : Set ℂ := {w | f w ≠ 0}
  let K := closedBall z r
  have hxR : x ∈ ball z R := ball_subset_ball hR.le hx
  have hConvex : Convex ℝ (ball z R) := convex_ball z R
  have hF : V ∈ codiscreteWithin (ball z R) := by
    rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected hConvex.isPreconnected with h | h
    · exact (hfx (h hxR)).elim
    · exact h
  have hFinite : (K \ V).Finite :=
    (isCompact_closedBall z r).finite_sdiff_of_mem_codiscreteWithin
      (codiscreteWithin_mono (closedBall_subset_ball hR) hF)
  have hPath := Mumford.ComplexOpenAvoidFinite.isPathConnected_ball_remove_finite z
    (nonempty_ball.mp ⟨x,hx⟩) hFinite
  have hx' : x ∈ ball z r \ (K \ V) := ⟨hx, fun h => h.2 hfx⟩
  have hy' : y ∈ ball z r \ (K \ V) := ⟨hy, fun h => h.2 hfy⟩
  exact (hPath.joinedIn x hx' y hy').mono (fun w hw => ⟨hw.1,
    fun hwf => hw.2 ⟨ball_subset_closedBall hw.1, fun hV => hV hwf⟩⟩)

/-- Two points in the inner ball where a fixed analytic function is
nonzero are joined in its nonvanishing region in the outer ball. -/
theorem joinedIn_nonvanishing_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c x y : E} {r : ℝ} {f : E → ℂ}
    (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (ball c r))
    (hx : x ∈ ball c (r/8)) (hy : y ∈ ball c (r/8)) (hfx : f x ≠ 0) (hfy : f y ≠ 0) :
    JoinedIn {w ∈ ball c r | f w ≠ 0} x y := by
  let line (z : ℂ) : E := x + z • (y-x)
  have hLine0 : line 0 = x := by simp [line]
  have hLine1 : line 1 = y := by simp [line, add_sub_cancel]
  have hLine (z : ℂ) (hz : z ∈ ball 0 3) : line z ∈ ball c r := by
    rw [mem_ball, dist_eq_norm] at hx hy ⊢
    have hzNorm : ‖z‖ < 3 := by simpa [mem_ball,dist_eq_norm] using hz
    have hd : ‖y - x‖ ≤ ‖y - c‖ + ‖x - c‖ := by
      simpa only [dist_eq_norm] using dist_triangle_right y x c
    calc
      ‖line z - c‖ = ‖(x-c) + z • (y-x)‖ := by congr 1; dsimp [line]; abel
      _ ≤ ‖x-c‖ + ‖z‖ * ‖y-x‖ := by
        rw [← norm_smul]
        exact norm_add_le _ _
      _ ≤ ‖x-c‖ + 3 * (‖y-c‖ + ‖x-c‖) := by
        gcongr
      _ < r := by linarith
  have hAnalyticLine (z : ℂ) : AnalyticAt ℂ line z := by
    change AnalyticAt ℂ (fun z : ℂ => x + z • (y-x)) z
    exact analyticAt_const.add (analyticAt_id.fun_smul analyticAt_const)
  have hAnalytic : AnalyticOnNhd ℂ (f ∘ line) (ball 0 3) :=
    fun z hz => (hf _ (hLine z hz)).comp (hAnalyticLine z)
  have hp := joinedIn_nonvanishing_subdisc (by norm_num : (2 : ℝ) < 3) hAnalytic
    (show (0 : ℂ) ∈ ball 0 2 from by simp) (show (1 : ℂ) ∈ ball 0 2 from by simp)
    (show f (line 0) ≠ 0 from hLine0 ▸ hfx) (show f (line 1) ≠ 0 from hLine1 ▸ hfy)
  have hCont : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
  have hMapped : JoinedIn {w ∈ ball c r | f w ≠ 0} (line 0) (line 1) :=
    (hp.map hCont.continuousOn).mono (by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨hLine z (ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3) hz.1), hz.2⟩)
  simpa only [hLine0, hLine1] using hMapped

/-- A dense subset is path connected if nearby points of it can be
connected by paths in the subset. The paths may leave the neighbourhood. -/
theorem isPathConnected_of_dense_local_paths {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    {U : Set X} (hU : Dense U)
    (hLoc : ∀ x : X, ∃ V : Set X, x ∈ V ∧ IsOpen V ∧
      ∀ y ∈ V ∩ U, ∀ z ∈ V ∩ U, JoinedIn U y z) :
    IsPathConnected U := by
  obtain ⟨s, hs⟩ := hU.nonempty
  let C : Set X := {x | ∀ᶠ y in 𝓝[U] x, JoinedIn U s y}
  have hVevent {V : Set X} (hVo : IsOpen V) {z : X} (hz : z ∈ V) :
      ∀ᶠ w in 𝓝[U] z, w ∈ V ∩ U :=
    (show ∀ᶠ w in 𝓝[U] z, w ∈ V from nhdsWithin_le_nhds (hVo.mem_nhds hz)).and
      self_mem_nhdsWithin
  have hChart (x : X) : ∃ V : Set X, x ∈ V ∧ IsOpen V ∧ ∀ z ∈ V, z ∈ C ↔ x ∈ C := by
    obtain ⟨V, hx, hVo, hv⟩ := hLoc x
    let _ : NeBot (𝓝[U] x) := mem_closure_iff_nhdsWithin_neBot.mp (hU x)
    obtain ⟨p, hp⟩ := (hVevent hVo hx).exists
    have h (z : X) (hz : z ∈ V) : z ∈ C ↔ JoinedIn U s p := by
      constructor
      · intro hzC
        let _ : NeBot (𝓝[U] z) := mem_closure_iff_nhdsWithin_neBot.mp (hU z)
        obtain ⟨y, hy, hsy⟩ := ((hVevent hVo hz).and hzC).exists
        exact hsy.trans (hv y hy p hp)
      · intro hsp
        exact (hVevent hVo hz).mono fun y hy => hsp.trans (hv p hp y hy)
    exact ⟨V, hx, hVo, fun z hz => (h z hz).trans (h x hx).symm⟩
  have hOpen : IsOpen C := isOpen_iff_forall_mem_open.mpr fun x hx => by
    obtain ⟨V, hxV, hVo, hV⟩ := hChart x
    exact ⟨V, fun y hy => (hV y hy).2 hx, hVo, hxV⟩
  have hClosed : IsClosed C := isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun x hx => by
    obtain ⟨V, hxV, hVo, hV⟩ := hChart x
    exact ⟨V, fun y hy hyC => hx ((hV y hy).1 hyC), hVo, hxV⟩)
  have hsC : s ∈ C := by
    obtain ⟨V, hsV, hVo, hV⟩ := hLoc s
    exact (hVevent hVo hsV).mono fun y hy => hV s ⟨hsV,hs⟩ y hy
  have hAll : C = univ := (show IsClopen C from ⟨hClosed,hOpen⟩).eq_univ ⟨s,hsC⟩
  refine ⟨s,hs, fun y hy => ?_⟩
  have hyC : y ∈ C := hAll ▸ mem_univ y
  obtain ⟨V, hyV, hVo, hV⟩ := hLoc y
  let _ : NeBot (𝓝[U] y) := mem_closure_iff_nhdsWithin_neBot.mp (hU y)
  obtain ⟨p, hp, hsp⟩ := ((hVevent hVo hyV).and hyC).exists
  exact hsp.trans (hV p hp y ⟨hyV,hy⟩)

#print axioms joinedIn_nonvanishing_subdisc
#print axioms joinedIn_nonvanishing_ball
#print axioms isPathConnected_of_dense_local_paths

end

end Mumford.ComplexAnalyticPathAvoidance
