import Mumford.CyclicPeriodBranchMotion
import Mumford.CyclicPeriodCoveringMap

/-! The explicit base marking has a continuous lift to the actual
cyclic equation. The normalized branch ratios also extend across the
ramification values. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology Set Metric
open scoped NNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- The normalized factor of the quotient of the moved and original
branch equations. The value at the corresponding branch is prescribed
by the fact that the marking is a translation there. -/
def branchMotionRatio (p q : IncidenceIndex → ℂ) (Φ : ℂ → ℂ) (i : IncidenceIndex) (t : ℂ) : ℂ :=
  if t = p i then 1 else (Φ t-q i)/(t-p i)

theorem branchMotionRatio_mul (p q : IncidenceIndex → ℂ) (Φ : ℂ → ℂ)
    (hΦ : ∀ i, Φ (p i) = q i) (i : IncidenceIndex) (t : ℂ) :
    branchMotionRatio p q Φ i t * (t-p i) = Φ t-q i := by
  by_cases h : t = p i
  · subst t
    simp [branchMotionRatio,hΦ]
  · simp only [branchMotionRatio,ite_eq_right h]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr h)

theorem branchMotionRatio_continuous (p q : IncidenceIndex → ℂ) (Φ : ℂ → ℂ)
    (hΦ : Continuous Φ) {r : ℝ} (hr : 0 < r)
    (hNear : ∀ i t, dist t (p i) ≤ r → Φ t = t+(q i-p i)) (i : IncidenceIndex) :
    Continuous (branchMotionRatio p q Φ i) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t = p i
  · subst t
    have hc : ContinuousAt (fun _ : ℂ => (1:ℂ)) (p i) := continuousAt_const
    apply hc.congr
    filter_upwards [Metric.ball_mem_nhds (p i) hr] with z hz
    by_cases hz' : z = p i
    · simp [branchMotionRatio,hz']
    · simp only [branchMotionRatio,ite_eq_right hz',hNear i z (Metric.mem_ball.mp hz).le]
      rw [show z+(q i-p i)-q i = z-p i by ring,div_self (sub_ne_zero.mpr hz')]
  · have hDiv : ContinuousAt (fun z => (Φ z-q i)/(z-p i)) t :=
      (hΦ.continuousAt.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.mpr ht)
    apply hDiv.congr
    filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds ht] with z hz
    simp only [branchMotionRatio,ite_eq_right (show z ≠ p i from hz)]

theorem branchMotionRatio_dist_le (p q : IncidenceIndex → ℂ) (Φ : ℂ → ℂ)
    (hPoint : ∀ i, Φ (p i) = q i) (η : ℝ≥0) (hLip : LipschitzWith η (fun t => Φ t-t))
    (i : IncidenceIndex) (t : ℂ) : dist (branchMotionRatio p q Φ i t) 1 ≤ η := by
  by_cases ht : t = p i
  · simp [branchMotionRatio,ht]
  · have hEq : branchMotionRatio p q Φ i t-1 =
        ((Φ t-t)-(Φ (p i)-p i))/(t-p i) := by
      simp only [branchMotionRatio,ite_eq_right ht,hPoint i]
      field_simp [sub_ne_zero.mpr ht]
      ring
    rw [dist_eq_norm,hEq,norm_div,div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr ht))]
    simpa only [dist_eq_norm] using hLip.dist_le_mul t (p i)

/-- The near-identity lift extends continuously even at the moving
branch values when the source is viewed through the base marking. -/
theorem exists_branchMotion_coveringRoot (b : CoverType) (p q : IncidenceIndex → ℂ)
    (Φ : ℂ → ℂ) (hΦ : Continuous Φ) (hPoint : ∀ i, Φ (p i) = q i)
    {r : ℝ} (hr : 0 < r) (hNear : ∀ i t, dist t (p i) ≤ r → Φ t = t+(q i-p i))
    (f : ℂ → ℂ) (ρ : ℝ)
    (hf : ∀ w ∈ Metric.ball (1:ℂ) ρ, f w ≠ 0 ∧ (f w)^b.coverDegree = w ∧ ContinuousAt f w)
    (hSmall : ∀ t, (∏ i : IncidenceIndex, (branchMotionRatio p q Φ i t)^branchExponent b i) ∈
      Metric.ball (1:ℂ) ρ) :
    ∃ u : ℂ → ℂ, Continuous u ∧
      (∀ t, u t = f (∏ i : IncidenceIndex, (branchMotionRatio p q Φ i t)^branchExponent b i)) ∧
      ∀ t, u t ≠ 0 ∧ u t ^ b.coverDegree *
        (coverBranchPolynomial b p).eval t = (coverBranchPolynomial b q).eval (Φ t) := by
  let R (t : ℂ) := ∏ i : IncidenceIndex, (branchMotionRatio p q Φ i t)^branchExponent b i
  let u := f ∘ R
  have hR : Continuous R := continuous_finsetProd _ (fun i _ =>
    (branchMotionRatio_continuous p q Φ hΦ hr hNear i).pow _)
  refine ⟨u,continuous_iff_continuousAt.mpr (fun t => (hf (R t) (hSmall t)).2.2.comp hR.continuousAt),
    fun _ => rfl,fun t => ?_⟩
  refine ⟨(hf (R t) (hSmall t)).1,?_⟩
  change (f (R t))^b.coverDegree * _ = _
  rw [(hf (R t) (hSmall t)).2.1,coverEvaluation_product,coverEvaluation_product]
  unfold R
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← mul_pow,branchMotionRatio_mul p q Φ hPoint]

/-- A lift of the branch marking gives a homeomorphism on the actual
cyclic equations, over any pair of corresponding base subsets. The lift
commutes with scalar deck transformations on the second coordinate. -/
def coverOver_baseTransport (b : CoverType) (p q : IncidenceIndex → ℂ) (Φ : ℂ ≃ₜ ℂ)
    (S T : Set ℂ) (hΦ : ∀ t, Φ t ∈ T ↔ t ∈ S) (u : ℂ → ℂ) (hu : Continuous u)
    (hU : ∀ t, u t ≠ 0 ∧ u t ^ b.coverDegree * (coverBranchPolynomial b p).eval t =
      (coverBranchPolynomial b q).eval (Φ t)) : coverOver b p S ≃ₜ coverOver b q T where
  toFun z := ⟨(Φ z.val.1,u z.val.1*z.val.2),(hΦ _).mpr z.property.1, by
    rw [mul_pow,z.property.2]
    exact (hU z.val.1).2⟩
  invFun z := ⟨(Φ.symm z.val.1,z.val.2/u (Φ.symm z.val.1)),(hΦ _).mp (by simpa using z.property.1), by
    rw [div_pow,z.property.2]
    have h := (hU (Φ.symm z.val.1)).2
    rw [Φ.apply_symm_apply] at h
    rw [←h,mul_div_cancel_left₀ _ (pow_ne_zero _ (hU (Φ.symm z.val.1)).1)]⟩
  left_inv z := by ext <;> simp [mul_div_cancel_left₀ _ (hU z.val.1).1]
  right_inv z := by ext <;> simp [←mul_div_assoc,mul_div_cancel_left₀ _ (hU (Φ.symm z.val.1)).1]
  continuous_toFun := by
    have h₁ : Continuous (fun z : coverOver b p S => z.val.1) := continuous_subtype_val.fst
    have h₂ : Continuous (fun z : coverOver b p S => z.val.2) := continuous_subtype_val.snd
    exact ((Φ.continuous.comp h₁).prodMk ((hu.comp h₁).mul h₂)).subtype_mk _
  continuous_invFun := by
    have h₁ : Continuous (fun z : coverOver b q T => Φ.symm z.val.1) :=
      Φ.symm.continuous.comp continuous_subtype_val.fst
    have h₂ : Continuous (fun z : coverOver b q T => z.val.2) := continuous_subtype_val.snd
    exact (h₁.prodMk (h₂.div (hu.comp h₁) (fun z => (hU (Φ.symm z.val.1)).1))).subtype_mk _

/-- Every sufficiently small movement of the actual branch configuration
has a global marking and a compatible homeomorphism of the unbranched
cyclic covers. The base marking fixes the compact paths. -/
theorem eventually_exists_branch_homeomorph_and_cover_lift_near_one (b : CoverType)
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (K : Set ℂ)
    (hK : IsCompact K) (hAvoid : K ⊆ (range p)ᶜ) (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ q in 𝓝 p, ∃ (Φ : ℂ ≃ₜ ℂ) (u : ℂ → ℂ),
      (∀ t ∈ K, Φ t = t) ∧ (∀ i, Φ (p i) = q i) ∧ Continuous u ∧
      (∀ i t, dist t (p i) ≤ r → Φ t = t+(q i-p i)) ∧
      (∀ t, (∀ i, 2*r ≤ dist t (p i)) → Φ t = t) ∧ (∀ t, dist (u t) 1 < ε) ∧
      (∀ t, u t ≠ 0 ∧ u t ^ b.coverDegree * (coverBranchPolynomial b p).eval t =
        (coverBranchPolynomial b q).eval (Φ t)) ∧
      (∃ H : unbranchedCover b p ≃ₜ unbranchedCover b q,
        ∀ z, (H z).val = (Φ z.val.1,u z.val.1*z.val.2)) ∧
      ∃ f : ℂ → ℂ, AnalyticAt ℂ f 1 ∧ f 1 = 1 ∧
        ∀ t, u t = f (∏ i : IncidenceIndex, (branchMotionRatio p q Φ i t)^branchExponent b i) := by
  obtain ⟨f,hf,hf₁,hPow⟩ := exists_analytic_unitRootAtOne b.coverDegree (Nat.pos_of_ne_zero b.coverDegree_ne_zero)
  have hNZ : ∀ᶠ w in 𝓝 (1:ℂ), f w ≠ 0 :=
    hf.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds (by rw [hf₁]; exact one_ne_zero))
  have hClose : ∀ᶠ w in 𝓝 (1:ℂ), dist (f w) 1 < ε := by
    have hB : Metric.ball (1:ℂ) ε ∈ 𝓝 (f 1) := by rw [hf₁]; exact Metric.ball_mem_nhds _ hε
    filter_upwards [hf.continuousAt.preimage_mem_nhds hB] with w hw
    exact Metric.mem_ball.mp hw
  have hfNear : ∀ᶠ w in 𝓝 (1:ℂ), (f w ≠ 0 ∧ (f w)^b.coverDegree = w ∧ ContinuousAt f w) ∧
      dist (f w) 1 < ε :=
    (hNZ.and (hPow.and (hf.eventually_analyticAt.mono (fun _ h => h.continuousAt)))).and hClose
  obtain ⟨ρ,hρ,hBall⟩ := Metric.eventually_nhds_iff.mp hfNear
  let G (x : IncidenceIndex → ℂ) := ∏ i : IncidenceIndex, (x i)^branchExponent b i
  have hG : Continuous G :=
    continuous_finsetProd _ (fun i _ => (continuous_apply i).pow _)
  let e : IncidenceIndex → ℂ := fun _ => 1
  have hGe : G e = 1 := by simp [G,e]
  have hNear : ∀ᶠ x in 𝓝 e, G x ∈ Metric.ball (1:ℂ) ρ :=
    hG.continuousAt.preimage_mem_nhds (by rw [hGe]; exact Metric.ball_mem_nhds _ hρ)
  obtain ⟨δ,hδ,hDelta⟩ := Metric.eventually_nhds_iff.mp hNear
  let η := Real.toNNReal (min (1/2) (δ/2))
  have hηVal : (η : ℝ) = min (1/2) (δ/2) := Real.coe_toNNReal _ (by positivity)
  have hη₀ : 0 < η := NNReal.coe_pos.mp (by rw [hηVal]; positivity)
  have hη₁ : η < 1 := NNReal.coe_lt_coe.mp (by rw [hηVal]; exact (min_le_left _ _).trans_lt (by norm_num))
  obtain ⟨r,hr,hMotion⟩ := eventually_exists_branch_homeomorph p hp K hK hAvoid η hη₀ hη₁
  refine ⟨r,hr,?_⟩
  filter_upwards [hMotion] with q hq
  obtain ⟨Φ,hFix,hPoint,hTranslate,hLip,hOutside⟩ := hq
  have hSmall (t : ℂ) : G (fun i => branchMotionRatio p q Φ i t) ∈ Metric.ball (1:ℂ) ρ := by
    apply hDelta
    apply lt_of_le_of_lt ((dist_pi_le_iff (by positivity : (0:ℝ) ≤ η)).mpr (fun i =>
      branchMotionRatio_dist_le p q Φ hPoint η hLip i t))
    rw [hηVal]
    exact (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨u,hu,hForm,hU⟩ := exists_branchMotion_coveringRoot b p q Φ Φ.continuous hPoint hr hTranslate f ρ
    (fun _ hw => (hBall (Metric.mem_ball.mp hw)).1) hSmall
  have hUnitClose (t : ℂ) : dist (u t) 1 < ε := by
    rw [hForm]
    exact (hBall (Metric.mem_ball.mp (hSmall t))).2
  have hRange (t : ℂ) : Φ t ∈ (range q)ᶜ ↔ t ∈ (range p)ᶜ := by
    change Φ t ∉ range q ↔ t ∉ range p
    rw [not_iff_not]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i,Φ.injective ((hPoint i).trans hi)⟩
    · rintro ⟨i,hi⟩
      exact ⟨i,(hPoint i).symm.trans (congrArg Φ hi)⟩
  exact ⟨Φ,u,hFix,hPoint,hu,hTranslate,hOutside,hUnitClose,hU,
    ⟨coverOver_baseTransport b p q Φ _ _ hRange u hu hU,fun _ => rfl⟩,f,hf,hf₁,hForm⟩

theorem eventually_exists_branch_homeomorph_and_cover_lift (b : CoverType)
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (K : Set ℂ)
    (hK : IsCompact K) (hAvoid : K ⊆ (range p)ᶜ) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ q in 𝓝 p, ∃ (Φ : ℂ ≃ₜ ℂ) (u : ℂ → ℂ),
      (∀ t ∈ K, Φ t = t) ∧ (∀ i, Φ (p i) = q i) ∧ Continuous u ∧
      (∀ t, u t ≠ 0 ∧ u t ^ b.coverDegree * (coverBranchPolynomial b p).eval t =
        (coverBranchPolynomial b q).eval (Φ t)) ∧
      ∃ H : unbranchedCover b p ≃ₜ unbranchedCover b q,
        ∀ z, (H z).val = (Φ z.val.1,u z.val.1*z.val.2) := by
  obtain ⟨r,hr,h⟩ := eventually_exists_branch_homeomorph_and_cover_lift_near_one b p hp K hK hAvoid 1 zero_lt_one
  refine ⟨r,hr,?_⟩
  filter_upwards [h] with q hq
  obtain ⟨Φ,u,hFix,hPoint,hu,_,_,_,hU,hH,_⟩ := hq
  exact ⟨Φ,u,hFix,hPoint,hu,hU,hH⟩

#print axioms branchMotionRatio_continuous
#print axioms branchMotionRatio_dist_le
#print axioms exists_branchMotion_coveringRoot
#print axioms eventually_exists_branch_homeomorph_and_cover_lift_near_one
#print axioms eventually_exists_branch_homeomorph_and_cover_lift

end

end Mumford.CyclicPeriodField
