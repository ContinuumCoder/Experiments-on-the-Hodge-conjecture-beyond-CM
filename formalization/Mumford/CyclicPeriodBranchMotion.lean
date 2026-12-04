import Mumford.CyclicPeriodCompactTransport
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-! Compactly supported homeomorphisms moving the marked branch points
give a common base marking for the nearby cyclic coverings. -/

namespace Mumford.CyclicPeriodField

open Mumford.Cubic Filter Topology Set Metric
open scoped NNReal

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private def diskBump (r : ℝ) (a t : ℂ) : ℝ := min 1 (max 0 (2-dist t a/r))

private theorem diskBump_eq_one {r : ℝ} (hr : 0 < r) {a t : ℂ} (ht : dist t a ≤ r) :
    diskBump r a t = 1 := by
  have hd : dist t a/r ≤ 1 := (div_le_one₀ hr).mpr ht
  exact min_eq_left ((by linarith : 1 ≤ 2-dist t a/r).trans (le_max_right _ _))

private theorem diskBump_eq_zero {r : ℝ} (hr : 0 < r) {a t : ℂ} (ht : 2*r ≤ dist t a) :
    diskBump r a t = 0 := by
  have hd : 2 ≤ dist t a/r := (le_div_iff₀ hr).mpr ht
  simp [diskBump,max_eq_left (by linarith : 2-dist t a/r ≤ 0)]

private theorem diskBump_lipschitz {r : ℝ} (hr : 0 < r) (a : ℂ) :
    LipschitzWith (Real.toNNReal r)⁻¹ (diskBump r a) := by
  have h : LipschitzWith (Real.toNNReal r)⁻¹ (fun t : ℂ => 2-dist t a/r) := by
    refine LipschitzWith.of_dist_le_mul (fun t s => ?_)
    have hDist := (LipschitzWith.dist_left a).dist_le_mul t s
    rw [Real.dist_eq,NNReal.coe_one,one_mul] at hDist
    rw [Real.dist_eq,show 2-dist t a/r-(2-dist s a/r) = -(dist t a-dist s a)/r by ring,
      abs_div,abs_neg,abs_of_pos hr,NNReal.coe_inv,Real.coe_toNNReal _ hr.le]
    simpa only [div_eq_mul_inv,mul_comm] using div_le_div_of_nonneg_right hDist hr.le
  exact (h.const_max 0).const_min 1

private def diskShift (r : ℝ) (p q : IncidenceIndex → ℂ) (t : ℂ) : ℂ :=
  ∑ i : IncidenceIndex, diskBump r (p i) t • (q i-p i)

private def diskShiftBound (r : ℝ) (p q : IncidenceIndex → ℂ) : ℝ≥0 :=
  ∑ i : IncidenceIndex, (Real.toNNReal r)⁻¹ * ‖q i-p i‖₊

private theorem diskShift_lipschitz {r : ℝ} (hr : 0 < r) (p q : IncidenceIndex → ℂ) :
    LipschitzWith (diskShiftBound r p q) (diskShift r p q) := by
  refine LipschitzWith.of_dist_le_mul (fun t s => ?_)
  rw [dist_eq_norm,diskShift,diskShift,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  simp only [diskShiftBound,NNReal.coe_sum,Finset.sum_mul,NNReal.coe_mul,coe_nnnorm]
  apply Finset.sum_le_sum
  intro i _
  rw [← sub_smul,norm_smul,Real.norm_eq_abs,← Real.dist_eq]
  exact (mul_le_mul_of_nonneg_right ((diskBump_lipschitz hr (p i)).dist_le_mul t s)
    (norm_nonneg (q i-p i))).trans_eq (by ring)

private theorem diskShift_eq_on_small_disk {r : ℝ} (hr : 0 < r) (p q : IncidenceIndex → ℂ)
    (hSep : ∀ i j, i ≠ j → 3*r ≤ dist (p i) (p j))
    (i : IncidenceIndex) (t : ℂ) (ht : dist t (p i) ≤ r) : diskShift r p q t = q i-p i := by
  classical
  rw [diskShift,Finset.sum_eq_single i]
  · rw [diskBump_eq_one hr ht,one_smul]
  · intro j _ hji
    have h := dist_triangle (p i) t (p j)
    rw [dist_comm (p i) t] at h
    rw [diskBump_eq_zero hr (show 2*r ≤ dist t (p j) by linarith [hSep j i hji,dist_comm (p j) (p i)]),zero_smul]
  · simp

private theorem diskShift_zero_off_disks {r : ℝ} (hr : 0 < r) (p q : IncidenceIndex → ℂ)
    (t : ℂ) (ht : ∀ i, 2*r ≤ dist t (p i)) : diskShift r p q t = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [diskBump_eq_zero hr (ht i),zero_smul]

private theorem exists_separated_disks_away_from_compact (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (K : Set ℂ) (hK : IsCompact K) (hAvoid : K ⊆ (range p)ᶜ) :
    ∃ r : ℝ, 0 < r ∧ (∀ i j, i ≠ j → 3*r ≤ dist (p i) (p j)) ∧
      ∀ t ∈ K, ∀ i, 2*r ≤ dist t (p i) := by
  have hN (i : IncidenceIndex) : ∀ᶠ z : ℂ in 𝓝 0,
      p i+z ∉ K ∪ (range p \ {p i}) := by
    have hClosed : IsClosed (K ∪ (range p \ {p i})) := hK.isClosed.union
      ((Set.finite_range p).sdiff.isClosed)
    have hPi : p i ∉ K ∪ (range p \ {p i}) := by
      rintro (hi | hi)
      · exact hAvoid hi ⟨i,rfl⟩
      · exact hi.2 rfl
    have hCont : ContinuousAt (fun z : ℂ => p i+z) (0:ℂ) := continuousAt_const.add continuousAt_id
    exact hCont.preimage_mem_nhds (hClosed.isOpen_compl.mem_nhds (by simpa using hPi))
  have hAll : ∀ᶠ z : ℂ in 𝓝 0, ∀ i, p i+z ∉ K ∪ (range p \ {p i}) :=
    Filter.eventually_all.mpr hN
  obtain ⟨ρ,hρ,hρp⟩ := Metric.eventually_nhds_iff.mp hAll
  refine ⟨ρ/4,by linarith,?_,?_⟩
  · intro i j hij
    by_contra h
    have hDist : dist (p j-p i) 0 < ρ := by
      rw [dist_zero_right,← dist_eq_norm,dist_comm]
      linarith
    have hh := hρp hDist i
    have he : p i+(p j-p i) = p j := by ring
    rw [he] at hh
    exact hh (Or.inr ⟨⟨j,rfl⟩, by simpa using fun he => hij (hp he.symm)⟩)
  · intro t ht i
    by_contra h
    have hDist : dist (t-p i) 0 < ρ := by
      rw [dist_zero_right,← dist_eq_norm]
      linarith
    have hh := hρp hDist i
    have he : p i+(t-p i) = t := by ring
    rw [he] at hh
    exact hh (Or.inl ht)

/-- For any prescribed small Lipschitz bound on the displacement, every
nearby ordered configuration is obtained by a homeomorphism of the base.
It fixes the selected compact paths and is a translation near each branch. -/
theorem eventually_exists_branch_homeomorph (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (K : Set ℂ) (hK : IsCompact K) (hAvoid : K ⊆ (range p)ᶜ)
    (η : ℝ≥0) (hη₀ : 0 < η) (hη₁ : η < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ q in 𝓝 p, ∃ Φ : ℂ ≃ₜ ℂ,
      (∀ t ∈ K, Φ t = t) ∧ (∀ i, Φ (p i) = q i) ∧
      (∀ i t, dist t (p i) ≤ r → Φ t = t+(q i-p i)) ∧
      LipschitzWith η (fun t => Φ t-t) ∧
      ∀ t, (∀ i, 2*r ≤ dist t (p i)) → Φ t = t := by
  obtain ⟨r,hr,hSep,hKdist⟩ := exists_separated_disks_away_from_compact p hp K hK hAvoid
  refine ⟨r,hr,?_⟩
  have hBound : Continuous (fun q : IncidenceIndex → ℂ => (diskShiftBound r p q : ℝ)) := by
    simp only [diskShiftBound,NNReal.coe_sum,NNReal.coe_mul,coe_nnnorm]
    fun_prop
  have hBound0 : (diskShiftBound r p p : ℝ) = 0 := by simp [diskShiftBound]
  have hN : ∀ᶠ q in 𝓝 p, (diskShiftBound r p q : ℝ) < η :=
    hBound.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds (by
      change (diskShiftBound r p p : ℝ) < η
      rw [hBound0]
      exact NNReal.coe_pos.mpr hη₀))
  filter_upwards [hN] with q hq
  let H := diskShift r p q
  let f (t : ℂ) := t+H t
  let I : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.refl ℂ ℂ
  have hLip : LipschitzWith η H := (diskShift_lipschitz hr p q).weaken (by exact_mod_cast hq.le)
  have hApp : ApproximatesLinearOn f (I : ℂ →L[ℂ] ℂ) univ η := by
    apply ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith.mpr
    have hfun : (f - ⇑(I : ℂ →L[ℂ] ℂ)) = H := by
      funext t
      change t+H t-t = H t
      ring
    rw [hfun]
    exact hLip.lipschitzOnWith
  let Φ := ApproximatesLinearOn.toHomeomorph f hApp (Or.inr (by simpa [I] using hη₁))
  have hΦ (t : ℂ) : Φ t = t+diskShift r p q t := rfl
  refine ⟨Φ,?_,?_,?_,?_,?_⟩
  · intro t ht
    rw [hΦ,diskShift_zero_off_disks hr p q t (hKdist t ht),add_zero]
  · intro i
    rw [hΦ,diskShift_eq_on_small_disk hr p q hSep i _ (by simpa using hr.le)]
    ring
  · intro i t ht
    rw [hΦ,diskShift_eq_on_small_disk hr p q hSep i t ht]
  · have heq : (fun t => Φ t-t) = H := by
      funext t
      rw [hΦ]
      change t+H t-t = H t
      ring
    rw [heq]
    exact hLip
  · intro t ht
    rw [hΦ,diskShift_zero_off_disks hr p q t ht,add_zero]

#print axioms eventually_exists_branch_homeomorph

end

end Mumford.CyclicPeriodField
