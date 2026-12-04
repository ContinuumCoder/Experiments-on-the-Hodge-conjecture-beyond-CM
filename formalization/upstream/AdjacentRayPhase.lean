import MumfordUpstream.CyclicPeriodPositiveBranchRotation
import MumfordUpstream.PolarCircleClipping

/-! Aligning the opposite parity of two adjacent real intervals
requires just a definite power of the positive local deck rotation. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Set

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem unitDirection_add (s t : ℝ) :
    unitDirection (s+t) = unitDirection s * unitDirection t := by
  simp [unitDirection,Complex.ofReal_add,add_mul,Complex.exp_add]

/-- An advance by k half-steps rotates a ray by the corresponding
explicit multiple of pi over the ramification index. -/
theorem intervalBranchRay_advance_halfSteps (m n k : ℕ) (r : ℝ) :
    intervalBranchRay m (n+k) r =
      intervalBranchRay m n r * unitDirection ((k : ℝ)*Real.pi/m) := by
  have h : intervalBranchRayAngle m (n+k) =
      intervalBranchRayAngle m n + (k : ℝ)*Real.pi/m := by
    simp only [intervalBranchRayAngle,Nat.cast_add,add_mul,add_div]
  change (r : ℂ)*unitDirection (intervalBranchRayAngle m (n+k)) =
    (r : ℂ)*unitDirection (intervalBranchRayAngle m n) * _
  rw [h,unitDirection_add,mul_assoc]

/-- The negative lift can be aligned just below the positive ray,
and its next stabilizer translate is just above it. -/
theorem adjacent_stabilizer_alignment
    (m a l : ℕ) (hm : 0 < m) (ha : a < 2*m) (hl : l < 2*m)
    (haEven : (-1 : ℂ)^a = 1) (hlOdd : (-1 : ℂ)^l = -1) :
    ∃ j : ℕ, l+2*j+1 = a+2*m ∧ l+2*(j+1) = a+2*m+1 := by
  have haE : Even a := by
    rcases Nat.even_or_odd a with h | h
    · exact h
    · rw [h.neg_one_pow] at haEven
      norm_num at haEven
  have hlO : Odd l := by
    rcases Nat.even_or_odd l with h | h
    · rw [h.neg_one_pow] at hlOdd
      norm_num at hlOdd
    · exact h
  obtain ⟨a',ha'⟩ := haE
  obtain ⟨l',hl'⟩ := hlO
  let j := a'+m-l'-1
  refine ⟨j,?_,?_⟩ <;> omega

/-- The concrete angles after that alignment, with the wrap in the
ray index removed by one full turn. -/
theorem adjacent_aligned_ray_phases (m a l j : ℕ) (hm : m ≠ 0)
    (hL : l+2*j+1 = a+2*m) (hU : l+2*(j+1) = a+2*m+1) (r : ℝ) :
    intervalBranchRay m (l+2*j) r =
      intervalBranchRay m a r * unitDirection (-Real.pi/m) ∧
    intervalBranchRay m (l+2*(j+1)) r =
      intervalBranchRay m a r * unitDirection (Real.pi/m) := by
  have h : intervalBranchRay m (l+2*j) r * unitDirection (Real.pi/m) =
      intervalBranchRay m a r := by
    calc
      _ = intervalBranchRay m (l+2*j+1) r := by
        rw [intervalBranchRay_advance_halfSteps m (l+2*j) 1 r]
        simp
      _ = _ := by rw [hL,intervalBranchRay_add_turn hm]
  have hInv : unitDirection (Real.pi/m) * unitDirection (-Real.pi/m) = 1 := by
    rw [← unitDirection_add,show Real.pi/(m:ℝ) + -Real.pi/m = 0 by ring]
    simp [unitDirection]
  refine ⟨?_,?_⟩
  · have he := congrArg (· * unitDirection (-Real.pi/m)) h
    rwa [mul_assoc,hInv,mul_one] at he
  · rw [hU,show a+2*m+1 = (a+1)+2*m by omega,intervalBranchRay_add_turn hm,
      intervalBranchRay_advance_halfSteps]
    simp

/-- On a ramification branch of order at least three these aligned
negative rays give one short arc past the positive radius, and the
next positive ray lies strictly outside the arc. -/
theorem adjacent_phase_bounds (m : ℕ) (hm : 3 ≤ m) :
    let θ := -Real.pi/m
    let ψ := Real.pi/m
    let φ := 2*Real.pi/m
    θ < 0 ∧ 0 < ψ ∧ -Real.pi < θ ∧ ψ < Real.pi ∧
      (-Real.pi < φ ∧ φ < Real.pi) ∧ φ ∉ Icc θ ψ := by
  intro θ ψ φ
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hM : 0 < (m : ℝ) := by linarith
  have hθ : θ < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hM
  have hψ : 0 < ψ := div_pos Real.pi_pos hM
  have hφ : 0 < φ := div_pos (by positivity) hM
  have hψπ : ψ < Real.pi := (div_lt_iff₀ hM).mpr (by nlinarith [Real.pi_pos])
  have hφπ : φ < Real.pi := (div_lt_iff₀ hM).mpr (by nlinarith [Real.pi_pos])
  have hOpp : θ = -ψ := by simp [θ,ψ,neg_div]
  refine ⟨hθ,hψ,by rw [hOpp]; exact neg_lt_neg hψπ,hψπ,
    ⟨(neg_lt_zero.mpr Real.pi_pos).trans hφ,hφπ⟩,?_⟩
  intro hh
  have hp : ψ < φ := div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hM
  exact (not_le.mpr hp) hh.2

/-- If both differences advance by the same number of stabilizer
steps, the regularizing arc still crosses only the first positive ray
as long as the advance is at most half a turn. -/
theorem adjacent_phase_bounds_steps (m k : ℕ) (hk : 0 < k) (hm : 2*k ≤ m) :
    let θ := -Real.pi/m
    let ψ := ((2*k-1 : ℕ) : ℝ)*Real.pi/m
    let φ := (2*k : ℕ)*Real.pi/m
    θ < 0 ∧ 0 < ψ ∧ -Real.pi < θ ∧ ψ < Real.pi ∧
      (-Real.pi < φ ∧ φ ≤ Real.pi) ∧ φ ∉ Icc θ ψ := by
  intro θ ψ φ
  have hmR : ((2*k : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
  have hkm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hk₁ : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hStep : ((2*k-1 : ℕ) : ℝ) < ((2*k : ℕ) : ℝ) := by exact_mod_cast (show 2*k-1 < 2*k by omega)
  have hStep₀ : 0 < ((2*k-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2*k-1 by omega)
  have hTheta : θ < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hkm
  have hPsi : 0 < ψ := div_pos (mul_pos hStep₀ Real.pi_pos) hkm
  have hThetaPi : -Real.pi < θ := by
    change -Real.pi < -Real.pi/(m : ℝ)
    apply (lt_div_iff₀ hkm).mpr
    simpa [neg_mul,one_mul] using mul_lt_mul_of_neg_left hk₁ (neg_lt_zero.mpr Real.pi_pos)
  have hPsiPhi : ψ < φ := div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hStep Real.pi_pos) hkm
  have hPhiPi : φ ≤ Real.pi := (div_le_iff₀ hkm).mpr (by
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hmR Real.pi_pos.le)
  have hPhiLow : -Real.pi < φ := (neg_lt_zero.mpr Real.pi_pos).trans (hPsi.trans hPsiPhi)
  exact ⟨hTheta,hPsi,hThetaPi,hPsiPhi.trans_le hPhiPi,⟨hPhiLow,hPhiPi⟩,
    fun h => (not_le.mpr hPsiPhi) h.2⟩

theorem adjacent_aligned_upper_ray_steps (m a l n k : ℕ) (hm : m ≠ 0) (hk : 0 < k)
    (hL : l+2*n+1 = a+2*m) (r : ℝ) :
    intervalBranchRay m (l+2*(n+k)) r =
      intervalBranchRay m a r * unitDirection (((2*k-1 : ℕ) : ℝ)*Real.pi/m) := by
  have h : l+2*(n+k) = (a+(2*k-1))+2*m := by omega
  rw [h,intervalBranchRay_add_turn hm,intervalBranchRay_advance_halfSteps]

/-- In order four a half-turn pair has a unique representative arc
whose positive sweep meets the specified positive lift. Its two
possible sweeps differ by the position of that lift inside the arc. -/
theorem gaussian_adjacent_ray_placement (a l : ℕ)
    (haEven : (-1 : ℂ)^a = 1) (hlOdd : (-1 : ℂ)^l = -1) :
    ∃ (n : ℕ) (θ ψ : ℝ), (n = 0 ∨ n = 2) ∧
      θ < 0 ∧ 0 < ψ ∧ -Real.pi < θ ∧ ψ < Real.pi ∧
      ∀ r : ℝ, intervalBranchRay 4 (l+2*n) r = intervalBranchRay 4 a r * unitDirection θ ∧
        intervalBranchRay 4 (l+2*(n+2)) r = intervalBranchRay 4 a r * unitDirection ψ := by
  obtain ⟨a',ha'⟩ : Even a := by
    rcases Nat.even_or_odd a with h | h
    · exact h
    · rw [h.neg_one_pow] at haEven
      norm_num at haEven
  obtain ⟨l',hl'⟩ : Odd l := by
    rcases Nat.even_or_odd l with h | h
    · rw [h.neg_one_pow] at hlOdd
      norm_num at hlOdd
    · exact h
  have hPlace : ∃ n t : ℕ, (n = 0 ∨ n = 2) ∧ (t = 1 ∨ t = 3) ∧
      (l+2*n+t)%8 = a%8 := by
    by_cases h₁ : (l+1)%8 = a%8
    · exact ⟨0,1,Or.inl rfl,Or.inl rfl,by simpa using h₁⟩
    by_cases h₂ : (l+3)%8 = a%8
    · exact ⟨0,3,Or.inl rfl,Or.inr rfl,by simpa using h₂⟩
    by_cases h₃ : (l+5)%8 = a%8
    · exact ⟨2,1,Or.inr rfl,Or.inl rfl,by simpa using h₃⟩
    exact ⟨2,3,Or.inr rfl,Or.inr rfl,by omega⟩
  obtain ⟨n,t,hn,ht,hnt⟩ := hPlace
  let θ := -((t : ℝ)*Real.pi/4)
  let ψ := ((4-t : ℕ) : ℝ)*Real.pi/4
  refine ⟨n,θ,ψ,hn,?_,?_,?_,?_,?_⟩
  · rcases ht with h | h <;> simp [θ,h] <;> linarith [Real.pi_pos]
  · rcases ht with h | h <;> norm_num [ψ,h] <;> linarith [Real.pi_pos]
  · rcases ht with h | h <;> norm_num [θ,h] <;> linarith [Real.pi_pos]
  · rcases ht with h | h <;> norm_num [ψ,h] <;> linarith [Real.pi_pos]
  intro r
  have hmod (k : ℕ) : intervalBranchRay 4 k r = intervalBranchRay 4 (k%8) r := by
    have h (j q : ℕ) : intervalBranchRay 4 (j+8*q) r = intervalBranchRay 4 j r := by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show j+8*(q+1) = (j+8*q)+2*4 by omega,intervalBranchRay_add_turn (by decide),ih]
    exact (congrArg (fun q => intervalBranchRay 4 q r) (Nat.mod_add_div k 8)).symm.trans (h _ _)
  have hSame (j k : ℕ) (hJK : j%8 = k%8) :
      intervalBranchRay 4 j r = intervalBranchRay 4 k r := by rw [hmod j,hmod k,hJK]
  have hLow := hSame (l+2*n+t) a hnt
  rw [intervalBranchRay_advance_halfSteps] at hLow
  change intervalBranchRay 4 (l+2*n) r * unitDirection ((t : ℝ)*Real.pi/4) =
    intervalBranchRay 4 a r at hLow
  have hInv : unitDirection ((t : ℝ)*Real.pi/4) * unitDirection θ = 1 := by
    rw [← unitDirection_add,show (t : ℝ)*Real.pi/4+θ = 0 by dsimp [θ]; ring]
    simp [unitDirection]
  refine ⟨?_,?_⟩
  · have h := congrArg (· * unitDirection θ) hLow
    rwa [mul_assoc,hInv,mul_one] at h
  · calc
      _ = intervalBranchRay 4 (a+(4-t)) r := hSame _ _ (by omega)
      _ = _ := intervalBranchRay_advance_halfSteps _ _ _ _

/-- The last and the first quarter-turns bound a half-circle
centered on the unrotated ray. -/
theorem gaussian_ray_quarterTurns (a : ℕ) (r : ℝ) :
    intervalBranchRay 4 (a+2*3) r = intervalBranchRay 4 a r * unitDirection (-Real.pi/2) ∧
    intervalBranchRay 4 (a+2*1) r = intervalBranchRay 4 a r * unitDirection (Real.pi/2) ∧
    intervalBranchRay 4 (a+2*2) r = intervalBranchRay 4 a r * unitDirection Real.pi := by
  have hQuarter (k : ℕ) :
      intervalBranchRay 4 (a+2*k) r =
        intervalBranchRay 4 a r * unitDirection ((k : ℝ)*Real.pi/2) := by
    rw [intervalBranchRay_advance_halfSteps]
    push_cast
    congr 2
    ring
  have hBack : intervalBranchRay 4 (a+2*3) r * unitDirection (Real.pi/2) =
      intervalBranchRay 4 a r := by
    calc
      _ = intervalBranchRay 4 ((a+2*3)+2) r := by
        rw [intervalBranchRay_advance_halfSteps (n := a+2*3)]
        push_cast
        congr 2
        ring
      _ = _ := by
        rw [show a+2*3+2 = a+2*4 by omega,intervalBranchRay_add_turn (by decide)]
  have hInv : unitDirection (Real.pi/2) * unitDirection (-Real.pi/2) = 1 := by
    rw [← unitDirection_add,show Real.pi/2+ -Real.pi/2 = 0 by ring]
    simp [unitDirection]
  refine ⟨?_,?_,?_⟩
  · have h := congrArg (· * unitDirection (-Real.pi/2)) hBack
    rwa [mul_assoc,hInv,mul_one] at h
  · simpa using hQuarter 1
  · have h := hQuarter 2
    convert h using 2
    norm_num <;> ring

#print axioms adjacent_stabilizer_alignment
#print axioms adjacent_aligned_ray_phases
#print axioms adjacent_phase_bounds
#print axioms adjacent_phase_bounds_steps
#print axioms adjacent_aligned_upper_ray_steps
#print axioms gaussian_adjacent_ray_placement
#print axioms gaussian_ray_quarterTurns

end

end MumfordUpstream.CyclicPeriodCompactCurve
