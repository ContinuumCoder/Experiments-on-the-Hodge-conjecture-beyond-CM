import Mumford.CubicToricNativeLogFour

/-! The cofactor transition for the oriented four-wedges of the two
native logarithmic Kähler frames. -/

namespace Mumford.Cubic.Toric

open KaehlerDifferential Matrix
open scoped Matrix

noncomputable section
set_option maxHeartbeats 4500000

private abbrev T (a : Fin 29) := NewtonChartTorus a

def oldLogFourWedge (a : Fin 29) (k : Fin 5) : ⋀[T a]^4 Ω[T a⁄ℂ] :=
  exteriorPower.ιMulti (T a) 4 fun j =>
    unitLogDifferential (K := ℂ) (monomialCoordinateUnit a (k.succAbove j))

def signOfOmission (i : Fin 5) : ℂ := (-1) ^ i.val

theorem signOfOmission_sq (i : Fin 5) :
    signOfOmission i * signOfOmission i = 1 := by
  unfold signOfOmission
  rw [← mul_pow]
  norm_num

theorem oldLogFourWedge_repr (a : Fin 29) (i k : Fin 5) :
    ((torusLogKaehlerBasis a).exteriorPower 4).repr (oldLogFourWedge a k) (omittedFourIndex i) =
      algebraMap ℂ (T a) (((complexChartMatrix a).submatrix i.succAbove k.succAbove).det) := by
  have h := native_logarithmicMinor a i k
  dsimp only at h
  change _ = _ at h
  exact h.trans ((algebraMap ℂ (T a)).map_det _).symm

private theorem oldLogFourWedge_weightedCoord (a : Fin 29) (z : Fin 5 → ℂ) (i k : Fin 5) :
    ((torusLogKaehlerBasis a).exteriorPower 4).repr
        (algebraMap ℂ (T a) (signOfOmission k * z k) • oldLogFourWedge a k) (omittedFourIndex i) =
      algebraMap ℂ (T a) (signOfOmission i * (complexChartMatrix a).det *
        (complexChartInverse a)ᵀ i k * z k) := by
  simp only [map_smul,Finsupp.smul_apply,smul_eq_mul,oldLogFourWedge_repr,← map_mul]
  apply congrArg (algebraMap ℂ (T a))
  calc
    _ = (signOfOmission i * signOfOmission i) * (signOfOmission k * z k *
      ((complexChartMatrix a).submatrix i.succAbove k.succAbove).det) := by
        rw [signOfOmission_sq,one_mul]
    _ = signOfOmission i * ((signOfOmission i * signOfOmission k) *
      ((complexChartMatrix a).submatrix i.succAbove k.succAbove).det) * z k := by ring
    _ = signOfOmission i * ((complexChartMatrix a).det * (complexChartInverse a)ᵀ i k) * z k := by
      change signOfOmission i * (((-1 : ℂ)^i.val * (-1 : ℂ)^k.val) * _) * z k = _
      rw [← pow_add,chartLogMinor_oriented]
    _ = _ := by rw [← mul_assoc]

def orientedOriginalTorusFour (a : Fin 29) (z : Fin 5 → ℂ) : ⋀[T a]^4 Ω[T a⁄ℂ] :=
  ∑ k, algebraMap ℂ (T a) (signOfOmission k * z k) • oldLogFourWedge a k

/-- In the genuine exterior power, the coefficients in the original
oriented frame transform by the inverse-transpose ray matrix. -/
theorem orientedOriginalTorusFour_repr (a : Fin 29) (z : Fin 5 → ℂ) (i : Fin 5) :
    ((torusLogKaehlerBasis a).exteriorPower 4).repr (orientedOriginalTorusFour a z) (omittedFourIndex i) =
      algebraMap ℂ (T a) (signOfOmission i * (complexChartMatrix a).det * logFourChange a z i) := by
  unfold orientedOriginalTorusFour logFourChange
  simp only [Matrix.mulVec,dotProduct,map_sum,Finsupp.finsetSum_apply,oldLogFourWedge_weightedCoord,
    Finset.mul_sum,mul_assoc]

theorem zeroPoleFourFrameRegular_iff_mixed (a : Fin 29) (u : LatticeCharacter) (z : Fin 5 → ℂ) :
    zeroPoleFourFrameRegular a u z ↔ ∀ i, logFourChange a z i ≠ 0 →
      ∀ j, (if j ∉ chartBoundaryIndices a ∧ j ≠ i then 1 else 0 : ℤ) ≤ characterPairing u ((chart a).point j) := by
  have hBound (j : Fin 5) : j ∉ chartBoundaryIndices a ↔ ((chart a).point j).val < 5 := by
    simp [chartBoundaryIndices]
  constructor
  · intro h i hi j
    obtain ⟨hNonneg,hOld⟩ := h j
    have hj : 0 ≤ characterPairing u ((chart a).point j) := by
      by_contra hn
      exact hi (congrFun (hNonneg (lt_of_not_ge hn)) i)
    by_cases h1 : j ∉ chartBoundaryIndices a ∧ j ≠ i
    · rw [if_pos h1]
      by_contra hn
      have hz : characterPairing u ((chart a).point j) = 0 := by omega
      exact hi (hOld ((hBound j).mp h1.1) hz i (Ne.symm h1.2))
    · simpa [h1] using hj
  · intro h j
    refine ⟨fun hj => ?_,fun hj hz i hne => ?_⟩
    · funext i
      by_contra hi
      have hge := h i hi j
      have hNonneg : (0 : ℤ) ≤ (if j ∉ chartBoundaryIndices a ∧ j ≠ i then 1 else 0) := by
        split <;> omega
      exact (not_lt_of_ge (hNonneg.trans hge) hj)
    · by_contra hi
      have hge := h i hi j
      rw [if_pos ⟨(hBound j).mpr hj,Ne.symm hne⟩,hz] at hge
      omega

/-- Regularity of the original torus four-frame on an actual Newton
chart is equivalent to its zero-pole ray criterion. -/
theorem orientedOriginalTorusFour_zeroPole_iff (a : Fin 29) (u : LatticeCharacter) (z : Fin 5 → ℂ) :
    torusLaurentMonomial a (fun j => characterPairing u ((chart a).point j)) • orientedOriginalTorusFour a z ∈
      Submodule.span (MvPolynomial (Fin 5) ℂ) (Set.range (nativeMixedFourBasis a (chartBoundaryIndices a))) ↔
    zeroPoleFourFrameRegular a u z := by
  let E := chartBoundaryIndices a
  let e (j : Fin 5) := characterPairing u ((chart a).point j)
  have hDet : (complexChartMatrix a).det ≠ 0 := by
    have h := congrArg Matrix.det (complexChartInverse_mul a)
    rw [det_mul,det_one] at h
    intro hz
    rw [hz,mul_zero] at h
    exact zero_ne_one h
  rw [mem_frameLattice_iff,zeroPoleFourFrameRegular_iff_mixed]
  have hCoord (i : Fin 5) :
      (nativeMixedFourBasis a E).repr (torusLaurentMonomial a e • orientedOriginalTorusFour a z)
          (omittedFourIndex i) ∈ Set.range (algebraMap (MvPolynomial (Fin 5) ℂ) (T a)) ↔
        (logFourChange a z i = 0 ∨
          ∀ j, (if j ∉ E ∧ j ≠ i then 1 else 0 : ℤ) ≤ e j) := by
    rw [nativeMixedFour_repr_torusMul,orientedOriginalTorusFour_repr,torusMulConstant_mem_polynomial_iff,
      torusLaurentMonomial_mem_polynomial_iff]
    have hSign : signOfOmission i ≠ 0 := by
      intro hz
      have h := signOfOmission_sq i
      rw [hz,zero_mul] at h
      exact zero_ne_one h
    simp only [mul_eq_zero,hSign,hDet,false_or]
    apply or_congr Iff.rfl
    apply forall_congr'
    intro j
    change 0 ≤ e j + omittedBoundaryOffset E i j ↔ _
    by_cases hj : j ∉ E ∧ j ≠ i <;> simp [omittedBoundaryOffset,hj] <;> omega
  constructor
  · intro h i hi
    exact ((hCoord i).mp (h (omittedFourIndex i))).resolve_left hi
  · intro h s
    obtain ⟨i,rfl⟩ := omittedFourIndex_bijective.surjective s
    apply (hCoord i).mpr
    by_cases hi : logFourChange a z i = 0
    · exact Or.inl hi
    · exact Or.inr (h i hi)

#print axioms orientedOriginalTorusFour_repr
#print axioms orientedOriginalTorusFour_zeroPole_iff

end
end Mumford.Cubic.Toric
