import Mumford.CubicToricZeroPoleFrame

/-! A character regular on all Newton charts satisfies exactly the
ordinary-coordinate conditions on the base. The same global support
occurs in the four-form coefficients with one allowed strict pole. -/

namespace Mumford.Cubic.Toric

set_option maxHeartbeats 5500000

def ordinaryCoefficientBound (k : Fin 6) (i : Fin 5) : ℤ :=
  if i.val ≠ k.val then 1 else 0

private abbrev oldRay (i : Fin 5) : Fin 11 := ⟨i.val,by omega⟩

private theorem oldRay_pairing (u : LatticeCharacter) (i : Fin 5) :
    characterPairing u (oldRay i) = u i := by
  unfold characterPairing
  simp_rw [coordinate_ray (oldRay i) i.isLt]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [show i.val ≠ j.val from fun h => hj (Fin.ext h.symm)]
  · simp

private theorem ordinaryCoefficientBound_nonneg (k : Fin 6) (i : Fin 5) :
    0 ≤ ordinaryCoefficientBound k i := by
  unfold ordinaryCoefficientBound
  split <;> omega

theorem zeroPole_globalCharacter_iff (u : LatticeCharacter) (k : Fin 6) :
    (∀ p, zeroPoleThreshold k p ≤ characterPairing u p) ↔
      ∀ i, ordinaryCoefficientBound k i ≤ u i := by
  constructor
  · intro h i
    simpa [zeroPoleThreshold,ordinaryCoefficientBound,i.isLt,oldRay_pairing] using h (oldRay i)
  · intro h p
    by_cases hp : p.val < 5
    · let i : Fin 5 := ⟨p.val,hp⟩
      have he : oldRay i = p := Fin.ext rfl
      rw [← he,oldRay_pairing]
      simpa [zeroPoleThreshold,ordinaryCoefficientBound,hp] using h i
    · rw [zeroPoleThreshold,if_neg (fun h => hp h.1)]
      exact Finset.sum_nonneg (fun i _ =>
        mul_nonneg ((ordinaryCoefficientBound_nonneg k i).trans (h i)) (Int.natCast_nonneg _))

private theorem simplePoleWeight_bound (k : Fin 5) (p : Fin 11) :
    rayThreshold k p ≤ ∑ i, ordinaryCoefficientBound (fourHeightIndex k) i * (ray p i : ℤ) := by
  revert k p
  decide

private theorem simplePole_oldRay (k i : Fin 5) :
    rayThreshold k (oldRay i) = ordinaryCoefficientBound (fourHeightIndex k) i := by
  revert k i
  decide

theorem simplePole_globalCharacter_iff (u : LatticeCharacter) (k : Fin 5) :
    (∀ p, rayThreshold k p ≤ characterPairing u p) ↔
      ∀ i, ordinaryCoefficientBound (fourHeightIndex k) i ≤ u i := by
  constructor
  · intro h i
    simpa only [oldRay_pairing,simplePole_oldRay] using h (oldRay i)
  · intro h p
    exact (simplePoleWeight_bound k p).trans (Finset.sum_le_sum
      (fun i _ => mul_le_mul_of_nonneg_right (h i) (Int.natCast_nonneg _)))

#print axioms zeroPole_globalCharacter_iff
#print axioms simplePole_globalCharacter_iff

end Mumford.Cubic.Toric
