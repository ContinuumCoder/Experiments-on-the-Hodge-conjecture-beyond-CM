import Mumford.CubicToricZeroPoleData
import Mumford.CubicToricCechBitSearch
import Mumford.CubicToricCharacterOverlap

/-! Bad rays for regular logarithmic forms, without a hypersurface
pole, collapse through triangles of the actual Newton fan. The sixth
threshold is the top form, for which every old ray has threshold one. -/

namespace Mumford.Cubic.Toric

set_option maxRecDepth 17000
set_option maxHeartbeats 25000000

def zeroPoleThreshold (k : Fin 6) (p : Fin 11) : ℤ :=
  if p.val < 5 ∧ p.val ≠ k.val then 1 else 0

def zeroPoleBad (u : LatticeCharacter) (k : Fin 6) (p : Fin 11) : Prop :=
  characterPairing u p < zeroPoleThreshold k p

instance (u : LatticeCharacter) (k : Fin 6) (p : Fin 11) : Decidable (zeroPoleBad u k p) :=
  inferInstanceAs (Decidable (characterPairing u p < zeroPoleThreshold k p))

def rayTriangle (p r q : Fin 11) : Prop :=
  ∃ a : Fin 29, rayInChart p a ∧ rayInChart r a ∧ rayInChart q a

instance (p r q : Fin 11) : Decidable (rayTriangle p r q) :=
  inferInstanceAs (Decidable (∃ a : Fin 29, rayInChart p a ∧ rayInChart r a ∧ rayInChart q a))

theorem zeroPoleRayTriangles_correct (p r q : Fin 11) :
    (zeroPoleRayTriangles p r).testBit q.val = true ↔ rayTriangle p r q := by
  revert p r q
  decide

private theorem zeroPoleAdjacent_correct (p q : Fin 11) :
    (adjacentRayBits p).testBit q.val = true ↔ rayAdjacent p q := by
  revert p q
  decide

def zeroPoleApex (s : List (Fin 11)) (p r : Fin 11) : Bool :=
  if p = r then
    s.all fun q => (q == p) || !(adjacentRayBits p).testBit q.val
  else
    s.contains r && (adjacentRayBits p).testBit r.val &&
      s.all fun q => (q == p) || (q == r) || !(adjacentRayBits p).testBit q.val ||
        (zeroPoleRayTriangles p r).testBit q.val

def zeroPoleCollapse (s : List (Fin 11)) : ℕ → Bool
  | 0 => s.isEmpty
  | n+1 =>
    match s.find? (fun p => (p :: s).any (zeroPoleApex s p)) with
    | none => s.isEmpty
    | some p => zeroPoleCollapse (s.filter (· != p)) n

def maskRayList (b : Fin 2048) : List (Fin 11) :=
  (List.finRange 11).filter (maskHas b)

theorem zeroPoleMask_collapses_or_excluded (b : Fin 2048) :
    zeroPoleCollapse (maskRayList b) 11 = true ∨ ∃ c : Fin 16, noncollapsingZeroPoleMasks c = b := by
  revert b
  decide

def zeroPoleMaskSign (b : Fin 2048) (p : Fin 11) : ℤ :=
  if maskHas b p then 1 else -1

def zeroPoleMaskBound (k : Fin 6) (b : Fin 2048) (p : Fin 11) : ℤ :=
  if maskHas b p then zeroPoleThreshold k p - 1 else -zeroPoleThreshold k p

private theorem zeroPoleFarkas_zero (b : Fin 16) (j : Fin 5) :
    (∑ p, (zeroPoleFarkasWeight b p : ℤ) *
      (zeroPoleMaskSign (noncollapsingZeroPoleMasks b) p * (ray p j : ℤ))) = 0 := by
  revert b j
  decide

private theorem zeroPoleFarkas_negative (b : Fin 16) (k : Fin 6) :
    (∑ p, (zeroPoleFarkasWeight b p : ℤ) * zeroPoleMaskBound k (noncollapsingZeroPoleMasks b) p) < 0 := by
  revert b k
  decide

theorem zeroPoleMask_contradiction (u : LatticeCharacter) (k : Fin 6) (B : Fin 2048)
    (weight : Fin 11 → ℕ)
    (hWeightZero : ∀ j : Fin 5, (∑ p, (weight p : ℤ) * (zeroPoleMaskSign B p * (ray p j : ℤ))) = 0)
    (hWeightNegative : (∑ p, (weight p : ℤ) * zeroPoleMaskBound k B p) < 0)
    (h : ∀ p, maskHas B p = true ↔ zeroPoleBad u k p) : False := by
  have hp (p : Fin 11) : zeroPoleMaskSign B p * characterPairing u p ≤ zeroPoleMaskBound k B p := by
    cases hb : maskHas B p
    · have hGood : ¬ zeroPoleBad u k p := fun hg => Bool.false_ne_true (hb.symm.trans ((h p).mpr hg))
      change ¬ characterPairing u p < zeroPoleThreshold k p at hGood
      simp [zeroPoleMaskSign,zeroPoleMaskBound,hb,le_of_not_gt hGood]
    · have hBad : characterPairing u p < zeroPoleThreshold k p := (h p).mp hb
      simp [zeroPoleMaskSign,zeroPoleMaskBound,hb]
      omega
  have hCompare : (∑ p, (weight p : ℤ) *
      (zeroPoleMaskSign B p * characterPairing u p)) ≤
      ∑ p, (weight p : ℤ) * zeroPoleMaskBound k B p :=
    Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hp p) (Int.natCast_nonneg _)
  have hZero : (∑ p, (weight p : ℤ) *
      (zeroPoleMaskSign B p * characterPairing u p)) = 0 := by
    simp only [characterPairing,Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, u j * ∑ p, (weight p : ℤ) *
          (zeroPoleMaskSign B p * (ray p j : ℤ)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
      _ = 0 := by simp [hWeightZero]
  exact (not_le_of_gt hWeightNegative) (hZero ▸ hCompare)

private theorem zeroPoleNoncollapsing_impossible (u : LatticeCharacter) (k : Fin 6) (b : Fin 16)
    (h : ∀ p, maskHas (noncollapsingZeroPoleMasks b) p = true ↔ zeroPoleBad u k p) : False :=
  zeroPoleMask_contradiction u k (noncollapsingZeroPoleMasks b) (zeroPoleFarkasWeight b)
    (zeroPoleFarkas_zero b) (zeroPoleFarkas_negative b k) h

private def encodeRayMask (s : Fin 11 → Bool) : List (Fin 11) → ℕ
  | [] => 0
  | p :: L => (if s p then 2 ^ p.val else 0) ||| encodeRayMask s L

private theorem encodeRayMask_lt (s : Fin 11 → Bool) (L : List (Fin 11)) : encodeRayMask s L < 2^11 := by
  induction L with
  | nil => change 0 < 2^11; decide
  | cons p L hL =>
    apply Nat.or_lt_two_pow _ hL
    split
    · exact Nat.pow_lt_pow_right (by decide) p.isLt
    · decide

private theorem encodeRayMask_correct (s : Fin 11 → Bool) (L : List (Fin 11)) (q : Fin 11) :
    (encodeRayMask s L).testBit q.val = true ↔ s q = true ∧ q ∈ L := by
  induction L with
  | nil => simp [encodeRayMask,Nat.testBit_zero]
  | cons p L hL =>
    rw [encodeRayMask,Nat.testBit_or,Bool.or_eq_true,hL,List.mem_cons]
    by_cases h : p = q
    · subst p
      cases hs : s q <;> simp [hs,Nat.testBit_two_pow,Nat.testBit_zero]
    · have hVal : p.val ≠ q.val := fun he => h (Fin.ext he)
      have hNe : q ≠ p := fun he => h he.symm
      cases hs : s p <;> simp [hs,hNe,Nat.testBit_two_pow,Nat.testBit_zero,hVal]

theorem zeroPole_exists_mask (u : LatticeCharacter) (k : Fin 6) :
    ∃ b : Fin 2048, ∀ p, maskHas b p = true ↔ zeroPoleBad u k p := by
  let s (p : Fin 11) := decide (zeroPoleBad u k p)
  let b : Fin 2048 := ⟨encodeRayMask s (List.finRange 11),encodeRayMask_lt s _⟩
  refine ⟨b,?_⟩
  intro p
  change (encodeRayMask s (List.finRange 11)).testBit p.val = true ↔ _
  rw [encodeRayMask_correct]
  simp [s,List.mem_finRange]

theorem zeroPole_exists_collapsingRayList (u : LatticeCharacter) (k : Fin 6) :
    ∃ s : List (Fin 11), zeroPoleCollapse s 11 = true ∧ (∀ p, p ∈ s ↔ zeroPoleBad u k p) := by
  obtain ⟨b,hB⟩ := zeroPole_exists_mask u k
  have hMem (p : Fin 11) : p ∈ maskRayList b ↔ zeroPoleBad u k p := by
    simp [maskRayList,List.mem_filter,hB,List.mem_finRange]
  refine ⟨maskRayList b,?_,hMem⟩
  rcases zeroPoleMask_collapses_or_excluded b with hc | ⟨c,hc⟩
  · exact hc
  · exact (zeroPoleNoncollapsing_impossible u k c (hc.symm ▸ hB)).elim

theorem zeroPoleApex_isolated {s : List (Fin 11)} {p : Fin 11} (h : zeroPoleApex s p p = true) :
    ∀ q ∈ s, q ≠ p → ¬ rayAdjacent p q := by
  intro q hq hn hAdj
  simp only [zeroPoleApex,if_pos rfl] at h
  have ha := List.all_eq_true.mp h q hq
  simp [hn,(zeroPoleAdjacent_correct p q).mpr hAdj] at ha

theorem zeroPoleApex_dominates {s : List (Fin 11)} {p r : Fin 11} (hn : p ≠ r)
    (h : zeroPoleApex s p r = true) :
    (r ∈ s ∧ rayAdjacent p r) ∧
      ∀ q ∈ s, q ≠ p → q ≠ r → rayAdjacent p q → rayTriangle p r q := by
  simp only [zeroPoleApex,if_neg hn,Bool.and_eq_true] at h
  refine ⟨⟨by simpa using h.1.1,(zeroPoleAdjacent_correct p r).mp h.1.2⟩,?_⟩
  intro q hq hqp hqr hAdj
  have ha := List.all_eq_true.mp h.2 q hq
  simpa [hqp,hqr,(zeroPoleAdjacent_correct p q).mpr hAdj,zeroPoleRayTriangles_correct] using ha

#print axioms zeroPoleMask_collapses_or_excluded
#print axioms zeroPole_exists_collapsingRayList

end Mumford.Cubic.Toric
