import Mumford.CubicToricCechData
import Mumford.CubicToricSimplePoleOrder

/-! Integral Farkas certificates rule out all disconnected bad-ray
patterns for the five simple-pole four-form characters. -/

namespace Mumford.Cubic.Toric

set_option maxRecDepth 12000
set_option maxHeartbeats 18000000

def rayMinimum : Fin 11 → ℕ := ![0,0,0,0,0,4,4,4,3,6,2]

theorem rayMinimum_eq_chart (a : Fin 29) (i : Fin 5) :
    rayMinimum ((chart a).point i) = minimumExponent a i := by
  revert a i
  decide

def oldBoundaryOffset (k : Fin 5) (p : Fin 11) : ℕ :=
  if p.val < 5 ∧ p.val ≠ k.val then 1 else 0

def rayThreshold (k : Fin 5) (p : Fin 11) : ℤ := (rayMinimum p : ℤ) + (oldBoundaryOffset k p : ℤ)

def characterPairing (u : Fin 5 → ℤ) (p : Fin 11) : ℤ := ∑ j, u j * (ray p j : ℤ)

def characterBadRay (u : Fin 5 → ℤ) (k : Fin 5) (p : Fin 11) : Prop :=
  characterPairing u p < rayThreshold k p

instance (u : Fin 5 → ℤ) (k : Fin 5) (p : Fin 11) : Decidable (characterBadRay u k p) :=
  inferInstanceAs (Decidable (characterPairing u p < rayThreshold k p))

def maskHas (b : Fin 2048) (p : Fin 11) : Bool := b.val.testBit p.val

private def maskSign (b : Fin 2048) (p : Fin 11) : ℤ := if maskHas b p then 1 else -1

private def maskBound (k : Fin 5) (b : Fin 2048) (p : Fin 11) : ℤ :=
  if maskHas b p then rayThreshold k p - 1 else -rayThreshold k p

private def farkasWeight (k : Fin 5) (b : Fin 80) (p : Fin 11) : ℤ :=
  (rayFarkasCoefficients (rayFarkasTable k b) p : ℤ)

private theorem farkas_zero (k : Fin 5) (b : Fin 80) (j : Fin 5) :
    (∑ p, farkasWeight k b p * (maskSign (disconnectedRayMasks b) p * (ray p j : ℤ))) = 0 := by
  revert k b j
  decide

private theorem farkas_negative (k : Fin 5) (b : Fin 80) :
    (∑ p, farkasWeight k b p * maskBound k (disconnectedRayMasks b) p) < 0 := by
  revert k b
  decide

theorem disconnected_mask_impossible (u : Fin 5 → ℤ) (k : Fin 5) (b : Fin 80)
    (h : ∀ p, maskHas (disconnectedRayMasks b) p = true ↔ characterBadRay u k p) : False := by
  let B := disconnectedRayMasks b
  have hp (p : Fin 11) : maskSign B p * characterPairing u p ≤ maskBound k B p := by
    cases hb : maskHas B p
    · have hGood : ¬ characterBadRay u k p := fun hg => Bool.false_ne_true (hb.symm.trans ((h p).mpr hg))
      change ¬ characterPairing u p < rayThreshold k p at hGood
      simp [maskSign,maskBound,hb,le_of_not_gt hGood]
    · have hBad : characterPairing u p < rayThreshold k p := (h p).mp hb
      simp [maskSign,maskBound,hb]
      omega
  have hCompare : (∑ p, farkasWeight k b p * (maskSign B p * characterPairing u p)) ≤
      ∑ p, farkasWeight k b p * maskBound k B p :=
    Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hp p) (Int.natCast_nonneg _)
  have hZero : (∑ p, farkasWeight k b p * (maskSign B p * characterPairing u p)) = 0 := by
    simp only [characterPairing,Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, u j * ∑ p, farkasWeight k b p * (maskSign B p * (ray p j : ℤ)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
      _ = 0 := by simp [B,farkas_zero]
  exact (not_le_of_gt (farkas_negative k b)) (hZero ▸ hCompare)

#print axioms disconnected_mask_impossible

end Mumford.Cubic.Toric
