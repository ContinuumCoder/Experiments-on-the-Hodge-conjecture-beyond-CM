import Mumford.CubicToricCharacterOverlap

/-! In the oriented four-wedge frame, an old boundary axis has an
ordinary differential and an exceptional ray has a logarithmic one.
The inverse lattice matrix identifies these local regularity
conditions with the five principal Laurent coefficient modules. -/

namespace Mumford.Cubic.Toric

open Matrix
open scoped Matrix

noncomputable section
set_option maxHeartbeats 8500000

def complexChartInverse (a : Fin 29) : Matrix (Fin 5) (Fin 5) ℂ :=
  (chartInverse a).map (Int.castRingHom ℂ)

theorem complexChartInverse_mul (a : Fin 29) :
    complexChartInverse a * complexChartMatrix a = 1 := by
  have hInt : chartInverse a * chartMatrix a = 1 := mul_eq_one_comm.mp (chartMatrix_mul_inverse a)
  have h := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℤ => M.map (Int.castRingHom ℂ)) hInt
  simpa only [Matrix.map_mul,Matrix.map_one,map_zero,map_one,complexChartInverse,complexChartMatrix] using h

def logFourChange (a : Fin 29) (z : Fin 5 → ℂ) : Fin 5 → ℂ :=
  (complexChartInverse a)ᵀ *ᵥ z

theorem logFourChange_inverse (a : Fin 29) (z : Fin 5 → ℂ) :
    (complexChartMatrix a)ᵀ *ᵥ logFourChange a z = z := by
  rw [logFourChange,mulVec_mulVec,← transpose_mul,complexChartInverse_mul,transpose_one,one_mulVec]

theorem logFourChange_zero_iff (a : Fin 29) (z : Fin 5 → ℂ) : logFourChange a z = 0 ↔ z = 0 := by
  constructor
  · intro h
    rw [← logFourChange_inverse a z,h,mulVec_zero]
  · rintro rfl
    exact mulVec_zero _

private theorem logFourChange_reverse (a : Fin 29) (v : Fin 5 → ℂ) :
    logFourChange a ((complexChartMatrix a)ᵀ *ᵥ v) = v := by
  have h := mul_eq_one_comm.mp (complexChartInverse_mul a)
  rw [logFourChange,mulVec_mulVec,← transpose_mul,h,transpose_one,one_mulVec]

private theorem row_coordinate_basis (a : Fin 29) (i : Fin 5) (h : ((chart a).point i).val < 5) (c : ℂ) :
    (complexChartMatrix a)ᵀ *ᵥ Pi.single i c = Pi.single ⟨((chart a).point i).val,h⟩ c := by
  funext k
  unfold mulVec dotProduct
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
    change ((ray ((chart a).point i) k : ℤ) : ℂ) * c =
      (Pi.single (⟨((chart a).point i).val,h⟩ : Fin 5) c : Fin 5 → ℂ) k
    rw [coordinate_ray ((chart a).point i) h]
    by_cases hk : k = (⟨((chart a).point i).val,h⟩ : Fin 5)
    · subst k
      simp
    · have hVal : ((chart a).point i).val ≠ k.val := fun he => hk (Fin.ext he.symm)
      simp [hVal,Pi.single_eq_of_ne hk]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private theorem supported_single_eq (z : Fin 5 → ℂ) (i : Fin 5)
    (hz : ∀ j, j ≠ i → z j = 0) : z = Pi.single i (z i) := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Pi.single_eq_of_ne h,hz j h]

theorem logFourChange_oldAxis (a : Fin 29) (i : Fin 5) (h : ((chart a).point i).val < 5) (z : Fin 5 → ℂ) :
    (∀ j ≠ i, logFourChange a z j = 0) ↔
      (∀ k : Fin 5, k.val ≠ ((chart a).point i).val → z k = 0) := by
  let k₀ : Fin 5 := ⟨((chart a).point i).val,h⟩
  constructor
  · intro hx k hk
    have he := supported_single_eq (logFourChange a z) i hx
    have he' : z = Pi.single k₀ (logFourChange a z i) := by
      rw [← row_coordinate_basis a i h,← he,logFourChange_inverse]
    rw [he',Pi.single_eq_of_ne (fun h' => hk (congrArg Fin.val h'))]
  · intro hx j hj
    have he := supported_single_eq z k₀ (fun k hk => hx k (fun hv => hk (Fin.ext hv)))
    have he' : logFourChange a z = Pi.single i (z k₀) := by
      rw [← logFourChange_reverse a (Pi.single i (z k₀)),row_coordinate_basis a i h]
      exact congrArg (logFourChange a) he
    rw [he',Pi.single_eq_of_ne hj]

def fourFrameChartRegular (a : Fin 29) (u : LatticeCharacter) (z : Fin 5 → ℂ) : Prop :=
  ∀ i : Fin 5,
    let p := (chart a).point i
    (characterPairing u p < (minimumExponent a i : ℤ) → logFourChange a z = 0) ∧
    (p.val < 5 → characterPairing u p = (minimumExponent a i : ℤ) →
      ∀ j ≠ i, logFourChange a z j = 0)

/-- Character by character, regularity of the pullback in the actual
four-wedge frame imposes the same thresholds as the coefficient
ideals. The common determinant of the chart frame is a unit. -/
theorem fourFrameChartRegular_iff (a : Fin 29) (u : LatticeCharacter) (z : Fin 5 → ℂ) :
    fourFrameChartRegular a u z ↔
      ∀ k : Fin 5, z k ≠ 0 → faceCharacterLattice a Finset.univ k u := by
  constructor
  · intro h k hk i _
    obtain ⟨hLower,hOld⟩ := h i
    rw [chartCharacterPowers_eq_pairing]
    let p := (chart a).point i
    have hB : (minimumExponent a i : ℤ) ≤ characterPairing u p := by
      apply le_of_not_gt
      intro hlt
      exact hk (congrFun ((logFourChange_zero_iff a z).mp (hLower hlt)) k)
    unfold rayThreshold oldBoundaryOffset
    rw [rayMinimum_eq_chart]
    split
    · rename_i hh
      have hNe : characterPairing u p ≠ (minimumExponent a i : ℤ) := fun he =>
        hk ((logFourChange_oldAxis a i hh.1 z).mp (hOld hh.1 he) k (Ne.symm hh.2))
      dsimp [p] at hNe hB
      omega
    · simpa using hB
  · intro h i
    let p := (chart a).point i
    have hBound (k : Fin 5) (hk : z k ≠ 0) :
        rayThreshold k p ≤ characterPairing u p := by
      simpa only [chartCharacterPowers_eq_pairing] using h k hk i (Finset.mem_univ i)
    refine ⟨fun hlt => (logFourChange_zero_iff a z).mpr ?_,fun hOld he => ?_⟩
    · funext k
      by_contra hk
      have hD := hBound k hk
      unfold rayThreshold at hD
      rw [rayMinimum_eq_chart] at hD
      have hm : 0 ≤ (oldBoundaryOffset k p : ℤ) := Int.natCast_nonneg _
      dsimp [p] at hlt hD hm
      omega
    · apply (logFourChange_oldAxis a i hOld z).mpr
      intro k hk
      by_contra hn
      have hD := hBound k hn
      unfold rayThreshold oldBoundaryOffset at hD
      rw [rayMinimum_eq_chart,if_pos ⟨hOld,Ne.symm hk⟩,he] at hD
      omega

theorem chartLogMinor_oriented (a : Fin 29) (i k : Fin 5) :
    (-1 : ℂ) ^ (i.val+k.val) * ((complexChartMatrix a).submatrix i.succAbove k.succAbove).det =
      (complexChartMatrix a).det * ((complexChartInverse a)ᵀ i k) := by
  have h : (complexChartMatrix a).adjugate = (complexChartMatrix a).det • complexChartInverse a := calc
    _ = complexChartInverse a * (complexChartMatrix a * (complexChartMatrix a).adjugate) := by
      rw [← Matrix.mul_assoc,complexChartInverse_mul,one_mul]
    _ = _ := by rw [Matrix.mul_adjugate,Matrix.mul_smul,mul_one]
  rw [← Matrix.adjugate_fin_succ_eq_det_submatrix, h]
  rfl

#print axioms fourFrameChartRegular_iff
#print axioms chartLogMinor_oriented

end
end Mumford.Cubic.Toric
