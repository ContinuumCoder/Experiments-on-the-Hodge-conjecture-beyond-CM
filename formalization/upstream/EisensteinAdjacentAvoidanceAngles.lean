import MumfordUpstream.CyclicPeriodNeighborRayPlacement

/-! The two translated circular arcs avoiding both original rays at a
fully ramified Eisenstein branch. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

private theorem unitDirection_add_eisenstein (s t : ℝ) :
    unitDirection (s+t) = unitDirection s * unitDirection t := by
  simp [unitDirection,Complex.ofReal_add,add_mul,Complex.exp_add]

private theorem intervalBranchRay_six_rel (u q : ℕ) (θ : ℝ) (r : ℝ)
    (k : ℕ) (h : (u+k)%12 = q%12)
    (hθ : θ = -((k : ℝ)*Real.pi/6)) :
    intervalBranchRay 6 u r = intervalBranchRay 6 q r * unitDirection θ := by
  have hL : intervalBranchRay 6 (u+k) r = intervalBranchRay 6 q r := by
    rw [intervalBranchRay_mod 6 (by decide) (u+k),intervalBranchRay_mod 6 (by decide) q,h]
  rw [intervalBranchRay_advance_halfSteps] at hL
  have hInv : unitDirection ((k : ℝ)*Real.pi/6)*unitDirection θ = 1 := by
    rw [← unitDirection_add_eisenstein,hθ,add_neg_cancel]
    simp [unitDirection]
  have e := congrArg (· * unitDirection θ) hL
  change (intervalBranchRay 6 u r*unitDirection ((k : ℝ)*Real.pi/6))*unitDirection θ = _ at e
  rwa [mul_assoc,hInv,mul_one] at e

theorem eisenstein_simple_adjacent_avoiding_rays (a l n : ℕ)
    (h : (l+2*n+1)%12 = a%12) (r : ℝ) :
    let q := intervalBranchRay 6 (a+10) r
    intervalBranchRay 6 a r = q*unitDirection (Real.pi/3) ∧
    intervalBranchRay 6 (a+4) r = q*unitDirection Real.pi ∧
    (intervalBranchRay 6 (l+2*(n+3)) r = q*unitDirection (-(5*Real.pi/6)) ∧
      intervalBranchRay 6 (l+2*(n+3+2)) r = q*unitDirection (-(Real.pi/6))) ∧
    (intervalBranchRay 6 (l+2*(n+4)) r = q*unitDirection (-(Real.pi/2)) ∧
      intervalBranchRay 6 (l+2*(n+4+2)) r = q*unitDirection (Real.pi/6)) := by
  intro q
  have hSame (u v : ℕ) (h : u%12 = v%12) :
      intervalBranchRay 6 u r = intervalBranchRay 6 v r := by
    rw [intervalBranchRay_mod 6 (by decide) u,intervalBranchRay_mod 6 (by decide) v,h]
  have hAhead (u k : ℕ) (θ : ℝ) (h : u%12 = ((a+10)+k)%12)
      (hθ : θ = (k : ℝ)*Real.pi/6) : intervalBranchRay 6 u r = q*unitDirection θ := by
    rw [hSame _ _ h,intervalBranchRay_advance_halfSteps,hθ]
    exact rfl
  refine ⟨hAhead a 2 _ (by omega) (by norm_num; ring),
    hAhead (a+4) 6 _ (by omega) (by norm_num),?_,?_⟩
  · refine ⟨intervalBranchRay_six_rel _ _ _ r 5 (by omega) (by norm_num),
      intervalBranchRay_six_rel _ _ _ r 1 (by omega) (by norm_num)⟩
  · refine ⟨intervalBranchRay_six_rel _ _ _ r 3 (by omega) (by norm_num; ring),
      hAhead _ 1 _ (by omega) (by norm_num)⟩

#print axioms eisenstein_simple_adjacent_avoiding_rays

end MumfordUpstream.CyclicPeriodCompactCurve
