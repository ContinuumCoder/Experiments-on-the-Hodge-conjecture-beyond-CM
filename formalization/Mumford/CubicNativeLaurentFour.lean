import Mumford.CubicNativeFourTransition
import Mumford.CubicToricNativeLaurent

/-! Arbitrary Laurent forms in the original frame and the coefficient
conditions for their extension on the actual polynomial Newton chart. -/

namespace Mumford.Cubic.Toric

open KaehlerDifferential Matrix
open scoped Matrix

noncomputable section
set_option maxHeartbeats 5500000

private abbrev T (a : Fin 29) := NewtonChartTorus a

def originalLaurentFour (a : Fin 29) (g : Fin 5 → LaurentRing) : ⋀[T a]^4 Ω[T a⁄ℂ] :=
  ∑ k, nativeLaurentTorusEquiv a (g k) • orientedOriginalTorusFour a (Pi.single k 1)

def mixedLaurentCoefficient (a : Fin 29) (E : Finset (Fin 5))
    (g : Fin 5 → LaurentRing) (i : Fin 5) : LaurentRing :=
  AddMonoidAlgebra.single (chartCharacterOfPowers a (omittedBoundaryOffset E i)) 1 *
    ∑ k, AddMonoidAlgebra.single 0 (signOfOmission i * (complexChartMatrix a).det *
      (complexChartInverse a)ᵀ i k) * g k

private theorem originalLaurentFour_torusRepr (a : Fin 29) (g : Fin 5 → LaurentRing) (i : Fin 5) :
    ((torusLogKaehlerBasis a).exteriorPower 4).repr (originalLaurentFour a g) (omittedFourIndex i) =
    nativeLaurentTorusEquiv a (∑ k, AddMonoidAlgebra.single 0
      (signOfOmission i * (complexChartMatrix a).det * (complexChartInverse a)ᵀ i k) * g k) := by
  simp only [originalLaurentFour,map_sum,Finsupp.finsetSum_apply,map_smul,Finsupp.smul_apply,smul_eq_mul,
    orientedOriginalTorusFour_repr,map_mul,nativeLaurentTorusEquiv_single_zero]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm,show logFourChange a (Pi.single k 1) i = (complexChartInverse a)ᵀ i k by
    unfold logFourChange
    rw [Matrix.mulVec_single]
    change (complexChartInverse a)ᵀ i k * 1 = _
    exact mul_one _]

theorem originalLaurentFour_mixedRepr (a : Fin 29) (E : Finset (Fin 5))
    (g : Fin 5 → LaurentRing) (i : Fin 5) :
    (nativeMixedFourBasis a E).repr (originalLaurentFour a g) (omittedFourIndex i) =
      nativeLaurentTorusEquiv a (mixedLaurentCoefficient a E g i) := by
  have h0 : torusLaurentMonomial a 0 = 1 := by simp [torusLaurentMonomial]
  have h := nativeMixedFour_repr_torusMul a E i 0 (originalLaurentFour a g)
  rw [h0,one_smul,zero_add,originalLaurentFour_torusRepr] at h
  rw [h,mixedLaurentCoefficient,map_mul,nativeLaurentTorusEquiv_single_one,
    chartCharacterPowers_characterOfPowers]

theorem mixedLaurentCoefficient_shift (a : Fin 29) (E : Finset (Fin 5)) (g : Fin 5 → LaurentRing)
    (i : Fin 5) (u : LatticeCharacter) :
    (mixedLaurentCoefficient a E g i).coeff (chartCharacterOfPowers a (omittedBoundaryOffset E i)+u) =
      signOfOmission i * (complexChartMatrix a).det * logFourChange a (fun k => (g k).coeff u) i := by
  rw [mixedLaurentCoefficient,AddMonoidAlgebra.coeff_single_mul_add,one_mul]
  simp only [AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,AddMonoidAlgebra.coeff_single_zero_mul,
    logFourChange,mulVec,dotProduct,Finset.mul_sum,mul_assoc]

private theorem mixedLaurentCoefficient_polynomial_iff (a : Fin 29) (g : Fin 5 → LaurentRing) (i : Fin 5) :
    nativeLaurentTorusEquiv a (mixedLaurentCoefficient a (chartBoundaryIndices a) g i) ∈
      Set.range (algebraMap (MvPolynomial (Fin 5) ℂ) (T a)) ↔
    ∀ u, logFourChange a (fun k => (g k).coeff u) i ≠ 0 →
      ∀ j, (if j ∉ chartBoundaryIndices a ∧ j ≠ i then 1 else 0 : ℤ) ≤ characterPairing u ((chart a).point j) := by
  rw [nativeLaurentTorusEquiv_mem_polynomial_iff]
  let E := chartBoundaryIndices a
  let v := chartCharacterOfPowers a (omittedBoundaryOffset E i)
  let l := mixedLaurentCoefficient a E g i
  have hDet : (complexChartMatrix a).det ≠ 0 := by
    have h := congrArg Matrix.det (complexChartInverse_mul a)
    rw [det_mul,det_one] at h
    exact fun hz => (zero_ne_one : (0 : ℂ) ≠ 1) (by simpa [hz] using h)
  have hSign : signOfOmission i ≠ 0 :=
    fun h => (zero_ne_one : (0 : ℂ) ≠ 1) (by simpa [h] using signOfOmission_sq i)
  have hSupp (u : LatticeCharacter) : v+u ∈ l.coeff.support ↔
      logFourChange a (fun k => (g k).coeff u) i ≠ 0 := by
    rw [Finsupp.mem_support_iff]
    change (mixedLaurentCoefficient a E g i).coeff
      (chartCharacterOfPowers a (omittedBoundaryOffset E i)+u) ≠ 0 ↔ _
    rw [mixedLaurentCoefficient_shift]
    simp [mul_eq_zero,hDet,hSign]
  have hPowers (u : LatticeCharacter) (j : Fin 5) : chartCharacterPowers a (v+u) j =
      omittedBoundaryOffset E i j + characterPairing u ((chart a).point j) := by
    change (chartMatrix a *ᵥ (v+u)) j = _
    rw [mulVec_add,Pi.add_apply, ← chartCharacterPowers_eq_pairing]
    change chartCharacterPowers a v j + chartCharacterPowers a u j = _
    rw [show chartCharacterPowers a v = omittedBoundaryOffset E i from chartCharacterPowers_characterOfPowers a _]
  have hBound (u : LatticeCharacter) (j : Fin 5) : 0 ≤ chartCharacterPowers a (v+u) j ↔
      (if j ∉ E ∧ j ≠ i then 1 else 0 : ℤ) ≤ characterPairing u ((chart a).point j) := by
    rw [hPowers,omittedBoundaryOffset]
    split <;> omega
  constructor
  · intro h u hu j
    exact (hBound u j).mp (h (v+u) ((hSupp u).mpr hu) j)
  · intro h w hw j
    let u := w-v
    have he : v+u = w := by simp [u,sub_eq_add_neg,add_comm,add_left_comm,add_assoc]
    rw [← he] at hw ⊢
    exact (hBound u j).mpr (h u ((hSupp u).mp hw) j)

/-- For any finite Laurent expansion, regularity in the native
exterior Kähler module is exactly the five Newton support conditions. -/
theorem originalLaurentFour_zeroPole_iff (a : Fin 29) (g : Fin 5 → LaurentRing) :
    originalLaurentFour a g ∈ Submodule.span (MvPolynomial (Fin 5) ℂ)
        (Set.range (nativeMixedFourBasis a (chartBoundaryIndices a))) ↔
      ∀ k, ∀ u ∈ (g k).coeff.support, ∀ j,
        zeroPoleThreshold (fourHeightIndex k) ((chart a).point j) ≤ characterPairing u ((chart a).point j) := by
  rw [mem_frameLattice_iff]
  constructor
  · intro h k u hu j
    have hz : zeroPoleFourFrameRegular a u (fun l => (g l).coeff u) := by
      apply (zeroPoleFourFrameRegular_iff_mixed a u _).mpr
      intro i hi
      have hS := h (omittedFourIndex i)
      rw [originalLaurentFour_mixedRepr] at hS
      exact (mixedLaurentCoefficient_polynomial_iff a g i).mp hS u hi
    exact (zeroPoleFourFrameRegular_iff a u _).mp hz k (Finsupp.mem_support_iff.mp hu) j
  · intro h s
    obtain ⟨i,rfl⟩ := omittedFourIndex_bijective.surjective s
    rw [originalLaurentFour_mixedRepr,mixedLaurentCoefficient_polynomial_iff]
    intro u hi
    have hz : zeroPoleFourFrameRegular a u (fun l => (g l).coeff u) :=
      (zeroPoleFourFrameRegular_iff a u _).mpr
        (fun k hk j => h k u (Finsupp.mem_support_iff.mpr hk) j)
    exact (zeroPoleFourFrameRegular_iff_mixed a u _).mp hz i hi

private theorem originalLaurentFour_torusRepr_matrix (a : Fin 29) (g : Fin 5 → LaurentRing) (i : Fin 5) :
    ((torusLogKaehlerBasis a).exteriorPower 4).repr (originalLaurentFour a g) (omittedFourIndex i) =
    algebraMap ℂ (T a) (signOfOmission i * (complexChartMatrix a).det) *
      (((complexChartInverse a)ᵀ.map (algebraMap ℂ (T a))) *ᵥ fun j => nativeLaurentTorusEquiv a (g j)) i := by
  rw [originalLaurentFour_torusRepr]
  simp only [map_sum,map_mul,nativeLaurentTorusEquiv_single_zero,Matrix.mulVec,dotProduct,Matrix.map_apply,
    Finset.mul_sum,mul_assoc]

theorem orientedFrame_factor_ne_zero (a : Fin 29) (i : Fin 5) :
    signOfOmission i * (complexChartMatrix a).det ≠ 0 := by
  have hSign : signOfOmission i ≠ 0 :=
    fun h => (zero_ne_one : (0 : ℂ) ≠ 1) (by simpa [h] using signOfOmission_sq i)
  have h := congrArg Matrix.det (complexChartInverse_mul a)
  rw [det_mul,det_one] at h
  exact mul_ne_zero hSign (fun hz => (zero_ne_one : (0 : ℂ) ≠ 1) (by simpa [hz] using h))

private theorem chartTransposeMap_mul_inverse (a : Fin 29) :
    (complexChartMatrix a)ᵀ.map (algebraMap ℂ (T a)) *
      (complexChartInverse a)ᵀ.map (algebraMap ℂ (T a)) = 1 := by
  rw [← Matrix.map_mul, ← Matrix.transpose_mul,complexChartInverse_mul,Matrix.transpose_one,Matrix.map_one]
  all_goals simp

theorem originalLaurentFour_bijective (a : Fin 29) : Function.Bijective (originalLaurentFour a) := by
  let M := (complexChartMatrix a)ᵀ.map (algebraMap ℂ (T a))
  let N := (complexChartInverse a)ᵀ.map (algebraMap ℂ (T a))
  have hMN : M * N = 1 := chartTransposeMap_mul_inverse a
  have hNM : N * M = 1 := mul_eq_one_comm.mp hMN
  let b := (torusLogKaehlerBasis a).exteriorPower 4
  constructor
  · intro g h hh
    have hVec : (N *ᵥ fun j => nativeLaurentTorusEquiv a (g j)) =
        (N *ᵥ fun j => nativeLaurentTorusEquiv a (h j)) := by
      funext i
      have hR := congrArg (fun w => b.repr w (omittedFourIndex i)) hh
      change b.repr (originalLaurentFour a g) (omittedFourIndex i) =
        b.repr (originalLaurentFour a h) (omittedFourIndex i) at hR
      simp only [b,originalLaurentFour_torusRepr_matrix] at hR
      let c := signOfOmission i * (complexChartMatrix a).det
      have hC : c ≠ 0 := orientedFrame_factor_ne_zero a i
      have hI := congrArg (fun z : T a => (algebraMap ℂ (T a) c⁻¹) * z) hR
      change algebraMap ℂ (T a) c⁻¹ *
          (algebraMap ℂ (T a) c * (N *ᵥ fun j => nativeLaurentTorusEquiv a (g j)) i) =
        algebraMap ℂ (T a) c⁻¹ *
          (algebraMap ℂ (T a) c * (N *ᵥ fun j => nativeLaurentTorusEquiv a (h j)) i) at hI
      have hu : algebraMap ℂ (T a) c⁻¹ * algebraMap ℂ (T a) c = 1 := by
        rw [← map_mul,inv_mul_cancel₀ hC,map_one]
      rw [← mul_assoc,← mul_assoc,hu,one_mul,one_mul] at hI
      exact hI
    have hG := congrArg (fun v => M *ᵥ v) hVec
    simp only [mulVec_mulVec,hMN,one_mulVec] at hG
    funext j
    exact (nativeLaurentTorusEquiv a).injective (congrFun hG j)
  · intro w
    let r (i : Fin 5) := algebraMap ℂ (T a) (signOfOmission i * (complexChartMatrix a).det)⁻¹ *
      b.repr w (omittedFourIndex i)
    let g (j : Fin 5) := (nativeLaurentTorusEquiv a).symm ((M *ᵥ r) j)
    refine ⟨g,b.repr.injective ?_⟩
    ext s
    obtain ⟨i,rfl⟩ := omittedFourIndex_bijective.surjective s
    simp only [b,originalLaurentFour_torusRepr_matrix,g,RingEquiv.apply_symm_apply]
    change algebraMap ℂ (T a) (signOfOmission i * (complexChartMatrix a).det) *
      (N *ᵥ (M *ᵥ r)) i = _
    rw [mulVec_mulVec,hNM,one_mulVec]
    dsimp only [r]
    rw [← mul_assoc, ← map_mul,
      mul_inv_cancel₀ (orientedFrame_factor_ne_zero a i),map_one,one_mul]

#print axioms originalLaurentFour_zeroPole_iff
#print axioms originalLaurentFour_bijective

end
end Mumford.Cubic.Toric
