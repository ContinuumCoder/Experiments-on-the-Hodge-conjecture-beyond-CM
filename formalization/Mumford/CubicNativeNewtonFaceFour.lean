import Mumford.CubicNativeLaurentFour

/-! The regularity comparison on every face of a maximal Newton chart,
including the intersections used in the covering Čech complex. -/

namespace Mumford.Cubic.Toric

noncomputable section
set_option maxHeartbeats 4500000

private theorem mixedLaurentCoefficient_face_range_iff (a : Fin 29) (S : NewtonFace)
    (hS : S ≤ maximalFace a) (g : Fin 5 → LaurentRing) (i : Fin 5) :
    nativeLaurentTorusEquiv a (mixedLaurentCoefficient a (chartBoundaryIndices a) g i) ∈
      Set.range (nativeFaceToTorus a S) ↔
    ∀ u, logFourChange a (fun k => (g k).coeff u) i ≠ 0 →
      ∀ j, (chart a).point j ∈ S.val →
        (if j ∉ chartBoundaryIndices a ∧ j ≠ i then 1 else 0 : ℤ) ≤ characterPairing u ((chart a).point j) := by
  rw [nativeFaceToTorus_mem_range_iff]
  let E := chartBoundaryIndices a
  let v := chartCharacterOfPowers a (omittedBoundaryOffset E i)
  let l := mixedLaurentCoefficient a E g i
  have hSupp (u : LatticeCharacter) : v+u ∈ l.coeff.support ↔
      logFourChange a (fun k => (g k).coeff u) i ≠ 0 := by
    rw [Finsupp.mem_support_iff]
    change (mixedLaurentCoefficient a E g i).coeff
      (chartCharacterOfPowers a (omittedBoundaryOffset E i)+u) ≠ 0 ↔ _
    rw [mixedLaurentCoefficient_shift]
    exact mul_ne_zero_iff.trans (and_iff_right (orientedFrame_factor_ne_zero a i))
  have hBound (u : LatticeCharacter) (j : Fin 5) : 0 ≤ characterPairing (v+u) ((chart a).point j) ↔
      (if j ∉ E ∧ j ≠ i then 1 else 0 : ℤ) ≤ characterPairing u ((chart a).point j) := by
    rw [characterPairing_add, ← chartCharacterPowers_eq_pairing a v,
      show chartCharacterPowers a v = omittedBoundaryOffset E i from chartCharacterPowers_characterOfPowers a _,
      omittedBoundaryOffset]
    split <;> omega
  constructor
  · intro h u hu j hj
    exact (hBound u j).mp (h (v+u) ((hSupp u).mpr hu) _ hj)
  · intro h w hw p hp
    let u := w-v
    have he : v+u = w := by simp [u,sub_eq_add_neg,add_left_comm]
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hS hp)
    rw [← he] at hw ⊢
    exact (hBound u j).mpr (h u ((hSupp u).mp hw) j hp)

private theorem mixedBounds_on_face_iff (a : Fin 29) (S : NewtonFace) (u : LatticeCharacter) (z : Fin 5 → ℂ) :
    (∀ i, logFourChange a z i ≠ 0 → ∀ j, (chart a).point j ∈ S.val →
      (if j ∉ chartBoundaryIndices a ∧ j ≠ i then 1 else 0 : ℤ) ≤ characterPairing u ((chart a).point j)) ↔
    (∀ k, z k ≠ 0 → ∀ j, (chart a).point j ∈ S.val →
      zeroPoleThreshold (fourHeightIndex k) ((chart a).point j) ≤ characterPairing u ((chart a).point j)) := by
  let v := chartCharacterOfPowers a fun j =>
    if (chart a).point j ∈ S.val then characterPairing u ((chart a).point j) else 1
  have hv (j : Fin 5) : characterPairing v ((chart a).point j) =
      if (chart a).point j ∈ S.val then characterPairing u ((chart a).point j) else 1 := by
    rw [← chartCharacterPowers_eq_pairing,chartCharacterPowers_characterOfPowers]
  constructor
  · intro h k hk j hj
    have hAll : zeroPoleFourFrameRegular a v z := by
      apply (zeroPoleFourFrameRegular_iff_mixed a v z).mpr
      intro i hi l
      rw [hv]
      by_cases hl : (chart a).point l ∈ S.val
      · simpa [hl] using h i hi l hl
      · rw [if_neg hl]
        split <;> omega
    have H := (zeroPoleFourFrameRegular_iff a v z).mp hAll k hk j
    rwa [hv,if_pos hj] at H
  · intro h i hi j hj
    have hAll : zeroPoleFourFrameRegular a v z := by
      apply (zeroPoleFourFrameRegular_iff a v z).mpr
      intro k hk l
      rw [hv]
      by_cases hl : (chart a).point l ∈ S.val
      · simpa [hl] using h k hk l hl
      · rw [if_neg hl,zeroPoleThreshold]
        split <;> omega
    have H := (zeroPoleFourFrameRegular_iff_mixed a v z).mp hAll i hi j
    rwa [hv,if_pos hj] at H

/-- Face restriction drops only the inequalities of its discarded rays.
The actual mixed Kähler coefficients stay in the face coordinate ring
exactly under the retained zero-pole bounds. -/
theorem originalLaurentFour_face_range_iff (a : Fin 29) (S : NewtonFace) (hS : S ≤ maximalFace a)
    (g : Fin 5 → LaurentRing) :
    (∀ s, (nativeMixedFourBasis a (chartBoundaryIndices a)).repr (originalLaurentFour a g) s ∈
      Set.range (nativeFaceToTorus a S)) ↔
    ∀ k, ∀ u ∈ (g k).coeff.support, ∀ p ∈ S.val,
      zeroPoleThreshold (fourHeightIndex k) p ≤ characterPairing u p := by
  constructor
  · intro h k u hu p hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (hS hp)
    apply (mixedBounds_on_face_iff a S u (fun l => (g l).coeff u)).mp _ k
      (Finsupp.mem_support_iff.mp hu) j hp
    intro i hi
    have hI := h (omittedFourIndex i)
    rw [originalLaurentFour_mixedRepr] at hI
    exact (mixedLaurentCoefficient_face_range_iff a S hS g i).mp hI u hi
  · intro h s
    obtain ⟨i,rfl⟩ := omittedFourIndex_bijective.surjective s
    rw [originalLaurentFour_mixedRepr,mixedLaurentCoefficient_face_range_iff a S hS]
    intro u hi
    exact (mixedBounds_on_face_iff a S u (fun l => (g l).coeff u)).mpr
      (fun k hk j hj => h k u (Finsupp.mem_support_iff.mpr hk) _ hj) i hi

#print axioms originalLaurentFour_face_range_iff

end
end Mumford.Cubic.Toric
