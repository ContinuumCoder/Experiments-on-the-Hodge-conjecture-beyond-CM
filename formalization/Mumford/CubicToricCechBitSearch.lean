import Mumford.CubicToricCechFarkas

/-! The finite search records the paths through actual chart rays.
Every mask either has one connected component or is included in the
independently checked list of excluded masks. -/

namespace Mumford.Cubic.Toric

set_option maxRecDepth 16000
set_option maxHeartbeats 25000000

def rayAdjacent (p q : Fin 11) : Prop := ∃ a : Fin 29, rayInChart p a ∧ rayInChart q a

instance (p q : Fin 11) : Decidable (rayAdjacent p q) :=
  inferInstanceAs (Decidable (∃ a : Fin 29, rayInChart p a ∧ rayInChart q a))

private theorem adjacentRayBits_correct (p q : Fin 11) :
    (adjacentRayBits p).testBit q.val = true ↔ rayAdjacent p q := by
  revert p q
  decide

def neighborBits (n : ℕ) : List (Fin 11) → ℕ
  | [] => 0
  | p :: L => (if n.testBit p.val then adjacentRayBits p else 0) ||| neighborBits n L

theorem neighborBits_correct (n : ℕ) (L : List (Fin 11)) (q : Fin 11) :
    (neighborBits n L).testBit q.val = true ↔
      ∃ p ∈ L, n.testBit p.val = true ∧ rayAdjacent p q := by
  induction L with
  | nil => simp [neighborBits,Nat.testBit_zero]
  | cons p L hL =>
    have hp : (if n.testBit p.val then adjacentRayBits p else 0).testBit q.val = true ↔
        n.testBit p.val = true ∧ rayAdjacent p q := by
      cases h : n.testBit p.val <;> simp [h,adjacentRayBits_correct,Nat.testBit_zero]
    rw [neighborBits,Nat.testBit_or,Bool.or_eq_true,hp,hL]
    simp only [List.mem_cons,exists_eq_or_imp,or_and_right,exists_or,exists_eq_left]

def rayReachBits (b : Fin 2048) (r : Fin 11) : ℕ → ℕ
  | 0 => 2 ^ r.val
  | n+1 =>
    let prev := rayReachBits b r n
    prev ||| (b.val &&& neighborBits prev (List.finRange 11))

def preferredRoot (b : Fin 2048) : Fin 11 :=
  ((List.finRange 11).find? (maskHas b)).getD 0

theorem preferredRoot_mem (b : Fin 2048) (p : Fin 11) (hp : maskHas b p = true) :
    maskHas b (preferredRoot b) = true := by
  revert b p
  decide

theorem connected_mask_certificate (b : Fin 2048) :
    (rayReachBits b (preferredRoot b) 3 &&& b.val = b.val) ∨
      ∃ c : Fin 80, disconnectedRayMasks c = b := by
  revert b
  decide

#print axioms connected_mask_certificate

end Mumford.Cubic.Toric
