import Mumford.CyclicPeriodCompactChartDomains
import Mathlib.Analysis.Complex.RemovableSingularity

/-! A removable limit in a finite ramification coordinate descends to
the base, and the finitely many removable base values can be filled. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology Set Metric

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

/-- Every sufficiently small nonzero base displacement has a small
ramified root, so the pullback limit descends without a choice of branch. -/
theorem tendsto_of_eventually_eq_ramified_pullback {m : ℕ} (hm : 0 < m) (a : ℂ)
    (A h : ℂ → ℂ) (hA : ContinuousAt A 0)
    (he : A =ᶠ[𝓝[≠] (0:ℂ)] (fun s => h (a+s^m))) :
    Tendsto h (𝓝[≠] a) (𝓝 (A 0)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hDist : ∀ᶠ s in 𝓝[≠] (0:ℂ), dist (A s) (A 0) < ε :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (hA.preimage_mem_nhds (Metric.ball_mem_nhds _ hε))
  have hBoth : ∀ᶠ s in 𝓝[≠] (0:ℂ), A s = h (a+s^m) ∧ dist (A s) (A 0) < ε := he.and hDist
  rw [eventually_nhdsWithin_iff] at hBoth
  obtain ⟨r,hr,hR⟩ := Metric.eventually_nhds_iff.mp hBoth
  have hClose : ∀ᶠ t in 𝓝[≠] a, dist t a < r^m :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (pow_pos hr _))
  have hNe : ∀ᶠ t in 𝓝[≠] a, t ≠ a := self_mem_nhdsWithin
  filter_upwards [hClose,hNe] with t ht hta
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (t-a) hm
  have hs₀ : s ≠ 0 := fun e => sub_ne_zero.mpr hta
    ((by simpa [e,zero_pow hm.ne'] using hs.symm) : t-a=0)
  have hNorm : ‖s‖^m = dist t a := by rw [←norm_pow,hs,dist_eq_norm]
  have hsSmall : ‖s‖ < r := by
    by_contra hn
    have hLe := pow_le_pow_left₀ (le_of_lt hr) (le_of_not_gt hn) m
    exact (not_le_of_gt ht) (hNorm ▸ hLe)
  have hAt : dist s 0 < r := by simpa [dist_zero_right] using hsSmall
  obtain ⟨hEq,hEps⟩ := hR hAt hs₀
  rw [hs,show a+(t-a)=t by ring] at hEq
  exact hEq ▸ hEps

/-- A holomorphic function on the finite marked-point complement with
the prescribed punctured limits admits an entire extension. -/
theorem exists_entire_extension_of_marked_limits (p : IncidenceIndex → ℂ) (h : ℂ → ℂ)
    (hHol : DifferentiableOn ℂ h (Set.range p)ᶜ)
    (hLimits : ∀ i : IncidenceIndex, ∃ L : ℂ, Tendsto h (𝓝[≠] (p i)) (𝓝 L)) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ t ∉ Set.range p, H t = h t) := by
  classical
  let S := Set.range p
  let H (t : ℂ) := if t ∈ S then Filter.limUnder (𝓝[≠] t) h else h t
  have hEq (t : ℂ) (ht : t ∉ S) : H t = h t := ite_eq_right ht
  have hOpen : IsOpen Sᶜ := (Set.finite_range p).isClosed.isOpen_compl
  have hOff (t : ℂ) (ht : t ∉ S) : DifferentiableAt ℂ H t := by
    have he : H =ᶠ[𝓝 t] h := by
      filter_upwards [hOpen.mem_nhds ht] with z hz
      exact hEq z hz
    exact (hHol.differentiableAt (hOpen.mem_nhds ht)).congr_of_eventuallyEq he
  refine ⟨H,?_ ,hEq⟩
  intro t
  by_cases ht : t ∈ S
  · obtain ⟨i,hi⟩ := ht
    obtain ⟨L,hLim⟩ := hLimits i
    rw [hi] at hLim
    let N := S \ ({t} : Set ℂ)
    have hN : IsClosed N := (Set.finite_range p).sdiff.isClosed
    have hNt : t ∉ N := by simp [N]
    have hOffS : ∀ᶠ z in 𝓝[≠] t, z ∉ S := by
      have hn : ∀ᶠ z in 𝓝[≠] t, z ∉ N :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (hN.isOpen_compl.mem_nhds hNt)
      have hne : ∀ᶠ z in 𝓝[≠] t, z ≠ t := self_mem_nhdsWithin
      filter_upwards [hn,hne] with z hz hzt
      exact fun h => hz ⟨h,fun he => hzt (Set.mem_singleton_iff.mp he)⟩
    have hD : ∀ᶠ z in 𝓝[≠] t, DifferentiableAt ℂ H z := hOffS.mono (fun z => hOff z)
    have hCont : ContinuousAt H t := by
      apply continuousWithinAt_compl_self.mp
      change Tendsto H (𝓝[≠] t) (𝓝 (H t))
      have htV : H t = L := by
        change (if t ∈ S then _ else _) = _
        rw [ite_eq_left (show t ∈ S from ⟨i,hi⟩)]
        exact hLim.limUnder_eq
      rw [htV]
      exact hLim.congr' (hOffS.mono (fun z hz => (hEq z hz).symm))
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hD hCont).differentiableAt
  · exact hOff t ht

#print axioms tendsto_of_eventually_eq_ramified_pullback
#print axioms exists_entire_extension_of_marked_limits

end

end Mumford.CyclicPeriodField
