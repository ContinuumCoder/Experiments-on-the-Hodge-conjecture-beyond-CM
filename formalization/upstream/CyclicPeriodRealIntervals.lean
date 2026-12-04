import MumfordUpstream.CyclicPeriodIntervalLift
import Mumford.ConstructibleAnalyticAvoidance

/-! A nonzero branch certificate can be realized with any prescribed
real order. Adjacent real branches then determine branch-free intervals. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Set Mumford.Cubic

noncomputable section

theorem exists_real_ordered_branchOpen (e : IncidenceIndex ≃ Fin 8)
    (f : MvPolynomial IncidenceIndex ℂ) (hf : f ≠ 0) :
    ∃ p : IncidenceIndex → ℝ, StrictMono (p ∘ e.symm) ∧
      MvPolynomial.eval (fun i => (p i : ℂ)) f ≠ 0 := by
  let S (i : IncidenceIndex) := Complex.ofReal ''
    Ioo (2 * ((e i).val : ℝ)) (2 * ((e i).val : ℝ) + 1)
  have hS (i : IncidenceIndex) : (S i).Infinite :=
    (Ioo_infinite (by linarith : 2 * ((e i).val : ℝ) < 2 * ((e i).val : ℝ) + 1)).image
      Complex.ofReal_injective.injOn
  have h (z : IncidenceIndex → ℂ) (hz : ∀ i, z i ∈ S i)
      (he : MvPolynomial.eval z f ≠ 0) :
      ∃ p : IncidenceIndex → ℝ, StrictMono (p ∘ e.symm) ∧
        MvPolynomial.eval (fun i => (p i : ℂ)) f ≠ 0 := by
    choose p hp₀ hp using hz
    refine ⟨p, ?_, ?_⟩
    · intro i j hij
      have hcast : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hij
      have hi := (hp₀ (e.symm i)).2
      have hj := (hp₀ (e.symm j)).1
      simp only [e.apply_symm_apply] at hi hj
      change p (e.symm i) < p (e.symm j)
      linarith
    · exact (congrArg (fun w => MvPolynomial.eval w f) (funext hp)).trans_ne he
  by_contra hn
  apply hf
  refine MvPolynomial.funext_set S hS (fun z hz => ?_)
  rw [map_zero]
  by_contra he
  exact hn (h z (fun i => hz i (Set.mem_univ _)) he)

/-- The open segment between adjacent ordered marked real points
contains none of the eight marked points. -/
theorem consecutive_real_branch_segment (e : IncidenceIndex ≃ Fin 8)
    (p : IncidenceIndex → ℝ) (hp : StrictMono (p ∘ e.symm)) (j : Fin 7) :
    let i₀ := e.symm j.castSucc
    let i₁ := e.symm j.succ
    let t (s : ℝ) : ℂ := ((1-s) * p i₀ + s * p i₁ : ℝ)
    Continuous t ∧ t 0 = (p i₀ : ℂ) ∧ t 1 = (p i₁ : ℂ) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1, t s ∉ range (fun i => (p i : ℂ)) := by
  dsimp only
  let u := p (e.symm j.castSucc)
  let v := p (e.symm j.succ)
  let T (s : ℝ) := (1-s)*u+s*v
  change Continuous (fun s => (T s : ℂ)) ∧ (T 0 : ℂ) = u ∧ (T 1 : ℂ) = v ∧ _
  have hUV : u < v := hp (show j.castSucc < j.succ from Nat.lt_succ_self _)
  have hT : Continuous T := ((continuous_const.sub continuous_id).mul continuous_const).add
    (continuous_id.mul continuous_const)
  refine ⟨Complex.continuous_ofReal.comp hT, ?_, ?_, ?_⟩
  · simp [T]
  · simp [T]
  · intro s hs
    rintro ⟨i,hi⟩
    have he : p i = T s := Complex.ofReal_injective hi
    have hLeft : u < p i := by
      rw [he]
      change u < (1-s)*u+s*v
      nlinarith [mul_pos hs.1 (sub_pos.mpr hUV)]
    have hRight : p i < v := by
      rw [he]
      change (1-s)*u+s*v < v
      nlinarith [mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr hUV)]
    have hEq : (p ∘ e.symm) (e i) = p i := congrArg p (e.symm_apply_apply i)
    have h₀ : j.castSucc < e i := hp.lt_iff_lt.mp (hEq.symm ▸ hLeft)
    have h₁ : e i < j.succ := hp.lt_iff_lt.mp (hEq.symm ▸ hRight)
    change j.val < (e i).val at h₀
    change (e i).val < j.val + 1 at h₁
    omega

#print axioms exists_real_ordered_branchOpen
#print axioms consecutive_real_branch_segment

end

end MumfordUpstream.CyclicPeriodCompactCurve
