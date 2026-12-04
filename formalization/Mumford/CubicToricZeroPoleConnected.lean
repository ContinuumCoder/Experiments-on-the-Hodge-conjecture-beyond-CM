import Mumford.CubicToricZeroPoleMasks
import Mumford.CubicToricZeroPoleConnectedData

/-! Connectivity in the same zero-pole masks, including the top-form
threshold with all five old boundary coordinates present. -/

namespace Mumford.Cubic.Toric

set_option maxRecDepth 13000
set_option maxHeartbeats 15000000

private abbrev weight (b : Fin 80) := zeroPoleConnectedWeights (zeroPoleConnectedWeightIndex b)

private theorem zeroPoleConnected_zero (b : Fin 80) (j : Fin 5) :
    (∑ p, (weight b p : ℤ) * (zeroPoleMaskSign (disconnectedRayMasks b) p * (ray p j : ℤ))) = 0 := by
  revert b j
  decide

private theorem zeroPoleConnected_negative (k : Fin 6) (b : Fin 80) :
    (∑ p, (weight b p : ℤ) * zeroPoleMaskBound k (disconnectedRayMasks b) p) < 0 := by
  revert k b
  decide

def zeroPoleRayStep (u : LatticeCharacter) (k : Fin 6) (p q : Fin 11) : Prop :=
  zeroPoleBad u k p ∧ zeroPoleBad u k q ∧ rayAdjacent p q

private theorem zeroPoleReachBits_correct (b : Fin 2048) (u : LatticeCharacter) (k : Fin 6)
    (hB : ∀ p, maskHas b p = true ↔ zeroPoleBad u k p)
    (r : Fin 11) (hr : zeroPoleBad u k r) (n : ℕ) (q : Fin 11)
    (hq : (rayReachBits b r n).testBit q.val = true) :
    zeroPoleBad u k q ∧ Relation.ReflTransGen (zeroPoleRayStep u k) r q := by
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

theorem zeroPole_exists_badRay_root (u : LatticeCharacter) (k : Fin 6)
    (hNonempty : ∃ p, zeroPoleBad u k p) :
    ∃ r, zeroPoleBad u k r ∧
      ∀ q, zeroPoleBad u k q → Relation.ReflTransGen (zeroPoleRayStep u k) r q := by
  obtain ⟨b,hB⟩ := zeroPole_exists_mask u k
  obtain ⟨p,hp⟩ := hNonempty
  let r := preferredRoot b
  have hr := (hB r).mp (preferredRoot_mem b p ((hB p).mpr hp))
  refine ⟨r,hr,fun q hq => ?_⟩
  rcases connected_mask_certificate b with hc | ⟨c,he⟩
  · have hqBit : b.val.testBit q.val = true := (hB q).mpr hq
    have hqReach := congrArg (fun n : ℕ => n.testBit q.val) hc
    rw [Nat.testBit_and,hqBit,Bool.and_true] at hqReach
    exact (zeroPoleReachBits_correct b u k hB r hr 3 q hqReach).2
  · exact (zeroPoleMask_contradiction u k (disconnectedRayMasks c) (weight c)
      (zeroPoleConnected_zero c) (zeroPoleConnected_negative k c) (he.symm ▸ hB)).elim

#print axioms zeroPole_exists_badRay_root

end Mumford.Cubic.Toric
