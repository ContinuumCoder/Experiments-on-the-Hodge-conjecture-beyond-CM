import Mumford.CubicToricZeroPoleMasks
import Mumford.CubicToricLogFourFrame

/-! With no strict-transform pole, the same torus four-wedge frame
has threshold zero along the exceptional rays. Along an old axis,
only the wedge omitting that axis may have exponent zero. -/

namespace Mumford.Cubic.Toric

noncomputable section
set_option maxHeartbeats 5700000

abbrev fourHeightIndex (k : Fin 5) : Fin 6 := ⟨k.val,by omega⟩

def zeroPoleFourFrameRegular (a : Fin 29) (u : LatticeCharacter) (z : Fin 5 → ℂ) : Prop :=
  ∀ i : Fin 5,
    let p := (chart a).point i
    (characterPairing u p < 0 → logFourChange a z = 0) ∧
    (p.val < 5 → characterPairing u p = 0 → ∀ j ≠ i, logFourChange a z j = 0)

theorem zeroPoleFourFrameRegular_iff (a : Fin 29) (u : LatticeCharacter) (z : Fin 5 → ℂ) :
    zeroPoleFourFrameRegular a u z ↔
      ∀ k : Fin 5, z k ≠ 0 → ∀ i : Fin 5,
        zeroPoleThreshold (fourHeightIndex k) ((chart a).point i) ≤ characterPairing u ((chart a).point i) := by
  constructor
  · intro h k hk i
    obtain ⟨hLower,hOld⟩ := h i
    let p := (chart a).point i
    have hB : 0 ≤ characterPairing u p := by
      apply le_of_not_gt
      intro hlt
      exact hk (congrFun ((logFourChange_zero_iff a z).mp (hLower hlt)) k)
    unfold zeroPoleThreshold
    split
    · rename_i hh
      have hNe : characterPairing u p ≠ 0 := fun he =>
        hk ((logFourChange_oldAxis a i hh.1 z).mp (hOld hh.1 he) k (Ne.symm hh.2))
      change 1 ≤ characterPairing u p
      omega
    · exact hB
  · intro h i
    let p := (chart a).point i
    refine ⟨fun hlt => (logFourChange_zero_iff a z).mpr ?_,fun hOld he => ?_⟩
    · funext k
      by_contra hk
      have hB := h k hk i
      have hNonneg : 0 ≤ zeroPoleThreshold (fourHeightIndex k) p := by
        unfold zeroPoleThreshold
        split <;> norm_num
      exact (not_le_of_gt hlt) (hNonneg.trans hB)
    · apply (logFourChange_oldAxis a i hOld z).mpr
      intro k hk
      by_contra hn
      have hB := h k hn i
      unfold zeroPoleThreshold at hB
      have hNe : p.val ≠ (fourHeightIndex k).val := Ne.symm hk
      rw [if_pos ⟨hOld,hNe⟩,he] at hB
      omega

/-- In top degree all ordinary old boundary coordinates divide the
monomial. The exceptional coordinates have logarithmic differential. -/
theorem zeroPoleTopFrame_threshold (p : Fin 11) :
    zeroPoleThreshold 5 p = if p.val < 5 then 1 else 0 := by
  revert p
  decide

#print axioms zeroPoleFourFrameRegular_iff

end
end Mumford.Cubic.Toric
