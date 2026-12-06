import MumfordUpstream.CyclicPeriodAdjacentDeckPairing

/-! The neighboring rays give every positive local placement
needed for the primitive Eisenstein interval. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Set

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem intervalBranchRay_mod (m : ℕ) (hm : m ≠ 0) (k : ℕ) (r : ℝ) :
    intervalBranchRay m k r = intervalBranchRay m (k % (2*m)) r := by
  have h (i j : ℕ) : intervalBranchRay m (i+(2*m)*j) r = intervalBranchRay m i r := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ,← Nat.add_assoc,intervalBranchRay_add_turn hm,ih]
  exact (congrArg (fun q => intervalBranchRay m q r) (Nat.mod_add_div k (2*m))).symm.trans (h _ _)

private theorem unitDirection_add_local (s t : ℝ) :
    unitDirection (s+t) = unitDirection s * unitDirection t := by
  simp [unitDirection,Complex.ofReal_add,add_mul,Complex.exp_add]

/-- A congruence of ray indices specifies the actual argument of each
endpoint of the single crossing. The integer offset measures how far
the lower ray precedes the distinguished ray. -/
theorem adjacent_ray_phases_of_offset (m a l n step k : ℕ) (hm : m ≠ 0) (hk : k ≤ 2*step)
    (hLower : (l+2*n+k) % (2*m) = a % (2*m)) (r : ℝ) :
    let θ := -((k : ℝ)*Real.pi/m)
    let ψ := ((2*step-k : ℕ) : ℝ)*Real.pi/m
    intervalBranchRay m (l+2*n) r = intervalBranchRay m a r * unitDirection θ ∧
    intervalBranchRay m (l+2*(n+step)) r = intervalBranchRay m a r * unitDirection ψ := by
  intro θ ψ
  have hSame (i j : ℕ) (h : i % (2*m) = j % (2*m)) :
      intervalBranchRay m i r = intervalBranchRay m j r := by
    rw [intervalBranchRay_mod m hm i,intervalBranchRay_mod m hm j,h]
  have hLow := hSame (l+2*n+k) a hLower
  rw [intervalBranchRay_advance_halfSteps] at hLow
  have hInv : unitDirection ((k : ℝ)*Real.pi/m) * unitDirection θ = 1 := by
    rw [← unitDirection_add_local,show (k : ℝ)*Real.pi/m+θ = 0 by dsimp [θ]; ring]
    simp [unitDirection]
  refine ⟨?_,?_⟩
  · have e := congrArg (· * unitDirection θ) hLow
    rwa [mul_assoc,hInv,mul_one] at e
  · have he : l+2*(n+step) = (l+2*n+k)+(2*step-k) := by omega
    calc
      _ = intervalBranchRay m (l+2*n+k) r * unitDirection ψ := by
        rw [he,intervalBranchRay_advance_halfSteps]
      _ = _ := by rw [hSame (l+2*n+k) a hLower]

/-- Two allowed alignments at a simple Eisenstein branch differ by one
actual deck translate. Both positive circle arcs meet the same ray. -/
theorem eisenstein_simple_adjacent_ray_placements (a l : ℕ)
    (ha : a < 12) (hl : l < 12) (haEven : (-1 : ℂ)^a = 1) (hlOdd : (-1 : ℂ)^l = -1) :
    ∃ n : ℕ, (l+2*n+1) % 12 = a % 12 ∧
      (l+2*(n+5)+3) % 12 = a % 12 ∧
      ∀ r : ℝ,
      (intervalBranchRay 6 (l+2*n) r =
          intervalBranchRay 6 a r * unitDirection (-(Real.pi/6)) ∧
        intervalBranchRay 6 (l+2*(n+2)) r =
          intervalBranchRay 6 a r * unitDirection (Real.pi/2)) ∧
      (intervalBranchRay 6 (l+2*(n+5)) r =
          intervalBranchRay 6 a r * unitDirection (-(Real.pi/2)) ∧
        intervalBranchRay 6 (l+2*(n+5+2)) r =
          intervalBranchRay 6 a r * unitDirection (Real.pi/6)) := by
  have ha' : a < 2*6 := ha
  have hl' : l < 2*6 := hl
  obtain ⟨n,hn,_⟩ := adjacent_stabilizer_alignment 6 a l (by decide) ha' hl' haEven hlOdd
  have h₁ : (l+2*n+1) % 12 = a % 12 := by omega
  have h₃ : (l+2*(n+5)+3) % 12 = a % 12 := by omega
  refine ⟨n,h₁,h₃,fun r => ⟨?_,?_⟩⟩
  · have h := adjacent_ray_phases_of_offset 6 a l n 2 1 (by decide) (by decide) h₁ r
    norm_num at h
    convert h using 3 <;> ring
  · have h := adjacent_ray_phases_of_offset 6 a l (n+5) 2 3 (by decide) (by decide) h₃ r
    norm_num at h
    convert h using 3 <;> ring

/-- The repeated Eisenstein branch uses its order-three stabilizer.
Only the nearest angular placement crosses the specified ray. -/
theorem eisenstein_double_adjacent_ray_placement (a l : ℕ)
    (ha : a < 6) (hl : l < 6) (haEven : (-1 : ℂ)^a = 1) (hlOdd : (-1 : ℂ)^l = -1) :
    ∃ n : ℕ, (l+2*n+1) % 6 = a % 6 ∧
      ∀ r : ℝ,
        intervalBranchRay 3 (l+2*n) r =
          intervalBranchRay 3 a r * unitDirection (-(Real.pi/3)) ∧
        intervalBranchRay 3 (l+2*(n+1)) r =
          intervalBranchRay 3 a r * unitDirection (Real.pi/3) := by
  obtain ⟨n,hn,_⟩ := adjacent_stabilizer_alignment 3 a l (by decide) ha hl haEven hlOdd
  have h : (l+2*n+1) % 6 = a % 6 := by omega
  refine ⟨n,h,?_⟩
  intro r
  simpa using adjacent_ray_phases_of_offset 3 a l n 1 1 (by decide) (by decide) h r

/-- At a double branch, two steps after the crossing alignment the
replacement stays between both first tips. The reference direction
is the ray opposite the first lift. -/
theorem eisenstein_double_adjacent_avoiding_rays (a l n : ℕ)
    (h : (l+2*n+1)%6 = a%6) (r : ℝ) :
    let q := intervalBranchRay 3 (a+3) r
    intervalBranchRay 3 a r = q * unitDirection Real.pi ∧
    intervalBranchRay 3 (a+2) r = q * unitDirection (-(Real.pi/3)) ∧
    intervalBranchRay 3 (l+2*(n+2)) r = q * unitDirection 0 ∧
    intervalBranchRay 3 (l+2*((n+2)+1)) r = q * unitDirection (2*Real.pi/3) := by
  intro q
  have hs (x y : ℕ) (he : x%6 = y%6) : intervalBranchRay 3 x r = intervalBranchRay 3 y r := by
    rw [intervalBranchRay_mod 3 (by decide) x,intervalBranchRay_mod 3 (by decide) y,he]
  have hInv : unitDirection (Real.pi/3) * unitDirection (-(Real.pi/3)) = 1 := by
    rw [← unitDirection_add_local,add_neg_cancel]
    simp [unitDirection]
  refine ⟨?_,?_,?_,?_⟩
  · calc
      _ = intervalBranchRay 3 ((a+3)+3) r := hs _ _ (by omega)
      _ = _ := by
        rw [intervalBranchRay_advance_halfSteps]
        change q * unitDirection (3*Real.pi/3) = _
        rw [show 3*Real.pi/3 = Real.pi by ring]
  · have e : q = intervalBranchRay 3 (a+2) r * unitDirection (Real.pi/3) := by
      change intervalBranchRay 3 ((a+2)+1) r = _
      rw [intervalBranchRay_advance_halfSteps]
      simp
    have e' := congrArg (· * unitDirection (-(Real.pi/3))) e
    rw [mul_assoc,hInv,mul_one] at e'
    exact e'.symm
  · rw [hs _ (a+3) (by omega)]
    simp [q,unitDirection]
  · rw [hs _ ((a+3)+2) (by omega),intervalBranchRay_advance_halfSteps (n := a+3)]
    rfl

/-- Relative to the second ray of a deck-square difference at a
simple branch, its first deck translates bound a single directed arc. -/
theorem eisenstein_simple_diagonal_firstTranslate_rays (a : ℕ) (r : ℝ) :
    intervalBranchRay 6 (a+2*5) r = intervalBranchRay 6 a r * unitDirection (-(Real.pi/3)) ∧
    intervalBranchRay 6 (a+2*1) r = intervalBranchRay 6 a r * unitDirection (Real.pi/3) ∧
    intervalBranchRay 6 (a+2*4) r = intervalBranchRay 6 a r * unitDirection (-(2*Real.pi/3)) := by
  have hForward (a n : ℕ) : intervalBranchRay 6 (a+2*n) r =
      intervalBranchRay 6 a r * unitDirection ((n : ℝ)*Real.pi/3) := by
    rw [intervalBranchRay_advance_halfSteps]
    push_cast
    congr 2
    ring
  have hBack (n k : ℕ) (h : n+k=6) :
      intervalBranchRay 6 (a+2*n) r = intervalBranchRay 6 a r * unitDirection (-((k : ℝ)*Real.pi/3)) := by
    have e : intervalBranchRay 6 (a+2*n) r * unitDirection ((k : ℝ)*Real.pi/3) =
        intervalBranchRay 6 a r := by
      rw [← hForward,show a+2*n+2*k = a+2*6 by omega,intervalBranchRay_add_turn (by decide)]
    have hInv : unitDirection ((k : ℝ)*Real.pi/3) *
        unitDirection (-((k : ℝ)*Real.pi/3)) = 1 := by
      rw [← unitDirection_add_local,add_neg_cancel]
      simp [unitDirection]
    have he := congrArg (· * unitDirection (-((k : ℝ)*Real.pi/3))) e
    rwa [mul_assoc,hInv,mul_one] at he
  exact ⟨by simpa using hBack 5 1 (by decide),by simpa using hForward a 1,
    by simpa using hBack 4 2 (by decide)⟩

#print axioms adjacent_ray_phases_of_offset
#print axioms eisenstein_simple_adjacent_ray_placements
#print axioms eisenstein_double_adjacent_ray_placement
#print axioms eisenstein_double_adjacent_avoiding_rays
#print axioms eisenstein_simple_diagonal_firstTranslate_rays

end

end MumfordUpstream.CyclicPeriodCompactCurve
