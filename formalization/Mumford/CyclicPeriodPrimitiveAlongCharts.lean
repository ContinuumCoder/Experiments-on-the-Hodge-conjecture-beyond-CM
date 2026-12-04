import Mumford.CyclicPeriodGeometricDescent

/-! Analytic differentiation of the potential along any actual local
parametrization of the unbranched curve. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology Set Metric

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def primitiveAlong (b : CoverType) (p : IncidenceIndex → ℂ) (U : unbranchedCover b p → ℂ)
    (T Y : ℂ → ℂ) (s : ℂ) : ℂ := by
  classical
  exact if h : T s ∉ Set.range p ∧ (Y s)^b.coverDegree = (coverBranchPolynomial b p).eval (T s)
    then U ⟨(T s,Y s),h⟩ else 0

theorem primitiveAlong_value (b : CoverType) (p : IncidenceIndex → ℂ) (U : unbranchedCover b p → ℂ)
    (T Y : ℂ → ℂ) (s : ℂ)
    (h : T s ∉ Set.range p ∧ (Y s)^b.coverDegree = (coverBranchPolynomial b p).eval (T s)) :
    primitiveAlong b p U T Y s = U ⟨(T s,Y s),h⟩ := by simp [primitiveAlong,h]

private theorem eventually_eq_one_of_root (n : ℕ) (hn : n ≠ 0) {g : ℂ → ℂ} {x : ℂ}
    (hg : ContinuousAt g x) (hg₀ : g x = 1) (hRoots : ∀ᶠ z in 𝓝 x, (g z)^n = 1) :
    ∀ᶠ z in 𝓝 x, g z = 1 := by
  let S : Set ℂ := {z | z^n = 1} \ {1}
  have hP : (X^n-C (1:ℂ) : ℂ[X]) ≠ 0 := (monic_X_pow_sub_C _ hn).ne_zero
  have hF : {z : ℂ | z^n=1}.Finite := by
    have e : {z : ℂ | z^n=1} = {z | IsRoot (X^n-C (1:ℂ)) z} := by
      ext z
      simp [Polynomial.IsRoot,eval_pow,sub_eq_zero]
    rw [e]
    exact finite_setOfPred_isRoot hP
  have hS : S.Finite := hF.sdiff
  have hAvoid : g x ∉ S := by rw [hg₀]; simp [S]
  have hN : ∀ᶠ z in 𝓝 x, g z ∉ S := hg.preimage_mem_nhds (hS.isClosed.isOpen_compl.mem_nhds hAvoid)
  filter_upwards [hN,hRoots] with z hz hr
  by_contra he
  exact hz ⟨hr,fun h => he (Set.mem_singleton_iff.mp h)⟩

/-- The base-coordinate derivative formula holds along a genuine local
parametrization, even when its base parameter is not a uniformizer. -/
theorem hasDerivAt_primitiveAlong (b : CoverType) (p : IncidenceIndex → ℂ) (q : ℂ → ℂ)
    (U : unbranchedCover b p → ℂ)
    (hU : ∀ D : UnbranchedAnalyticDisk b p, ∃ G : ℂ → ℂ,
      ∀ t, ∀ ht : t ∈ Metric.ball D.center D.radius,
        U (D.point t ht) = G t ∧ HasDerivAt G (q t / D.root t) t)
    (T Y : ℂ → ℂ) (s v : ℂ) (hT : HasDerivAt T v s) (hY : ContinuousAt Y s)
    (hX : ∀ᶠ z in 𝓝 s, T z ∉ Set.range p ∧
      (Y z)^b.coverDegree = (coverBranchPolynomial b p).eval (T z)) :
    HasDerivAt (primitiveAlong b p U T Y) ((q (T s) / Y s)*v) s := by
  let x : unbranchedCover b p := ⟨(T s,Y s),hX.self_of_nhds⟩
  obtain ⟨D,hD⟩ := exists_unbranchedAnalyticDisk_through b p x
  have hC : D.center = T s := congrArg (fun z : unbranchedCover b p => z.val.1) hD
  have hTB : T s ∈ Metric.ball D.center D.radius := hC ▸ Metric.mem_ball_self D.radius_pos
  have hR : D.root (T s) = Y s := by
    rw [←hC]
    exact congrArg (fun z : unbranchedCover b p => z.val.2) hD
  have hB : ∀ᶠ z in 𝓝 s, T z ∈ Metric.ball D.center D.radius :=
    hT.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hTB)
  let R (z : ℂ) := Y z / D.root (T z)
  have hContR : ContinuousAt R s := hY.div
    ((D.root_analytic _ hTB).continuousAt.comp hT.continuousAt) (D.root_ne_zero hTB)
  have hR₁ : R s = 1 := by change Y s / D.root (T s) = 1; rw [←hR,div_self (D.root_ne_zero hTB)]
  have hPow : ∀ᶠ z in 𝓝 s, (R z)^b.coverDegree = 1 := by
    filter_upwards [hX,hB] with z hz hb
    change (Y z / D.root (T z))^b.coverDegree = 1
    rw [div_pow,hz.2,←D.covering_eq _ hb,div_self (pow_ne_zero _ (D.root_ne_zero hb))]
  have hUniq := eventually_eq_one_of_root _ b.coverDegree_ne_zero hContR hR₁ hPow
  obtain ⟨G,hG⟩ := hU D
  have hFunctions : primitiveAlong b p U T Y =ᶠ[𝓝 s] G ∘ T := by
    filter_upwards [hX,hB,hUniq] with z hz hb hr
    rw [primitiveAlong_value b p U T Y z hz]
    have he : (⟨(T z,Y z),hz⟩ : unbranchedCover b p) = D.point (T z) hb := by
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · change Y z = D.root (T z)
        exact (div_eq_one_iff_eq (D.root_ne_zero hb)).mp hr
    rw [he]
    exact (hG _ hb).1
  have h := HasDerivAt.comp (h := T) s (hG _ hTB).2 hT
  rw [hR] at h
  exact h.congr_of_eventuallyEq hFunctions

#print axioms hasDerivAt_primitiveAlong

end

end Mumford.CyclicPeriodField
