import Mumford.CubicToricCechBitSearch

/-! Connectivity of the bad-ray subcomplex for each character. The
subcomplex is computed in the actual fan, including old boundary rays
with zero pairing. -/

namespace Mumford.Cubic.Toric

set_option maxRecDepth 16000
set_option maxHeartbeats 25000000

private def encodingBits (s : Fin 11 → Bool) : List (Fin 11) → ℕ
  | [] => 0
  | p :: L => (if s p then 2 ^ p.val else 0) ||| encodingBits s L

private theorem encodingBits_lt (s : Fin 11 → Bool) (L : List (Fin 11)) : encodingBits s L < 2^11 := by
  induction L with
  | nil => change 0 < 2^11; decide
  | cons p L hL =>
    apply Nat.or_lt_two_pow _ hL
    split
    · exact Nat.pow_lt_pow_right (by decide) p.isLt
    · decide

private theorem encodingBits_correct (s : Fin 11 → Bool) (L : List (Fin 11)) (q : Fin 11) :
    (encodingBits s L).testBit q.val = true ↔ s q = true ∧ q ∈ L := by
  induction L with
  | nil => simp [encodingBits,Nat.testBit_zero]
  | cons p L hL =>
    rw [encodingBits,Nat.testBit_or,Bool.or_eq_true,hL,List.mem_cons]
    by_cases h : p = q
    · subst p
      cases hs : s q <;> simp [hs,Nat.testBit_two_pow,Nat.testBit_zero]
    · have hVal : p.val ≠ q.val := fun he => h (Fin.ext he)
      have hNe : q ≠ p := fun he => h he.symm
      cases hs : s p <;> simp [hs,hNe,Nat.testBit_two_pow,Nat.testBit_zero,hVal]

def badRayStep (u : Fin 5 → ℤ) (k : Fin 5) (p q : Fin 11) : Prop :=
  characterBadRay u k p ∧ characterBadRay u k q ∧ rayAdjacent p q

private theorem reachBits_correct (b : Fin 2048) (u : Fin 5 → ℤ) (k : Fin 5)
    (hB : ∀ p, maskHas b p = true ↔ characterBadRay u k p)
    (r : Fin 11) (hr : characterBadRay u k r) (n : ℕ) (q : Fin 11)
    (hq : (rayReachBits b r n).testBit q.val = true) :
    characterBadRay u k q ∧ Relation.ReflTransGen (badRayStep u k) r q := by
  induction n generalizing q with
  | zero =>
    have h : r = q := Fin.ext (of_decide_eq_true (by simpa [rayReachBits,Nat.testBit_two_pow] using hq))
    subst q
    exact ⟨hr,.refl⟩
  | succ n ih =>
    rw [rayReachBits,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true,neighborBits_correct] at hq
    rcases hq with hp | ⟨hqb,p,_,hp,hAdj⟩
    · exact ih q hp
    · obtain ⟨hpBad,hPath⟩ := ih p hp
      have hqBad := (hB q).mp hqb
      exact ⟨hqBad,hPath.tail ⟨hpBad,hqBad,hAdj⟩⟩

/-- If the bad rays are nonempty, they are joined to one root by paths
of bad rays sharing actual affine charts. -/
theorem exists_badRay_root (u : Fin 5 → ℤ) (k : Fin 5) (hne : ∃ p, characterBadRay u k p) :
    ∃ r, characterBadRay u k r ∧
      ∀ q, characterBadRay u k q → Relation.ReflTransGen (badRayStep u k) r q := by
  let s (p : Fin 11) := decide (characterBadRay u k p)
  let b : Fin 2048 := ⟨encodingBits s (List.finRange 11),encodingBits_lt s _⟩
  have hB (p : Fin 11) : maskHas b p = true ↔ characterBadRay u k p := by
    change (encodingBits s (List.finRange 11)).testBit p.val = true ↔ _
    rw [encodingBits_correct]
    simp [s,List.mem_finRange]
  obtain ⟨p,hp⟩ := hne
  let r := preferredRoot b
  have hr := (hB r).mp (preferredRoot_mem b p ((hB p).mpr hp))
  refine ⟨r,hr,fun q hq => ?_⟩
  rcases connected_mask_certificate b with hc | ⟨c,he⟩
  · have hqBit : b.val.testBit q.val = true := (hB q).mpr hq
    have he := congrArg (fun n : ℕ => n.testBit q.val) hc
    rw [Nat.testBit_and,hqBit,Bool.and_true] at he
    exact (reachBits_correct b u k hB r hr 3 q he).2
  · exact (disconnected_mask_impossible u k c (he.symm ▸ hB)).elim

#print axioms exists_badRay_root

end Mumford.Cubic.Toric
