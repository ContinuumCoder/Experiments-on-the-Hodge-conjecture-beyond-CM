import Mumford.CubicComplexWitness
import Mumford.CubicFramedSectionSpecialization

/-! The complex normalized Newton coefficients of the actual ordered
configuration agree with the coefficients of its explicit contours. -/

namespace Mumford.CubicPlaneConfiguration

open Polynomial Mumford.Cubic

noncomputable section
set_option maxHeartbeats 2200000

private theorem checkedFaceCoefficients_cast_cubic (j : Fin 2) :
    (Rat.castHom ℂ) ((checkedFaceCoefficients ℚ).cubic j) = (checkedFaceCoefficients ℂ).cubic j := by
  fin_cases j <;> norm_num [checkedFaceCoefficients]

private theorem checkedFaceCoefficients_cast_constant (j : Fin 2) :
    (Rat.castHom ℂ) ((checkedFaceCoefficients ℚ).constant j) = (checkedFaceCoefficients ℂ).constant j := by
  fin_cases j
  · change Rat.castHom ℂ (delta0 ℚ) = delta0 ℂ
    simpa [delta0,mapNewtonCoordinates] using
      map_newtonQuartic0 (Rat.castHom ℂ) (150 : ℚ)⁻¹ (35 : ℚ)⁻¹ ⟨0,0,0,1⟩
  · change Rat.castHom ℂ (delta1 ℚ) = delta1 ℂ
    simpa [delta1,mapNewtonCoordinates] using
      map_newtonQuartic1 (Rat.castHom ℂ) (150 : ℚ)⁻¹ (25 : ℚ)⁻¹ ⟨0,0,0,1⟩

private theorem checkedFaceCoefficients_cast_quartic (j : Fin 2) (a : NewtonAxis) :
    ((checkedFaceCoefficients ℚ).quartic j a).map (Rat.castHom ℂ) = (checkedFaceCoefficients ℂ).quartic j a := by
  let i := Rat.castHom ℂ
  fin_cases j
  · have h : i (delta0 ℚ) = delta0 ℂ := checkedFaceCoefficients_cast_constant 0
    have hQ : (newtonQuartic0 (C (150 : ℚ)⁻¹) (C (35 : ℚ)⁻¹) (a.slice X)).map i =
        newtonQuartic0 (C (150 : ℂ)⁻¹) (C (35 : ℂ)⁻¹) (a.slice X) := by
      simpa only [mapNewtonCoordinates_slice,coe_mapRingHom,Polynomial.map_C,map_X,map_inv₀,map_ofNat]
        using map_newtonQuartic0 (mapRingHom i) (C (150 : ℚ)⁻¹) (C (35 : ℚ)⁻¹) (a.slice X)
    change (edge0 ℚ a).map i = edge0 ℂ a
    simp only [edge0,Polynomial.map_sub,Polynomial.map_C,h,hQ]
  · have h : i (delta1 ℚ) = delta1 ℂ := checkedFaceCoefficients_cast_constant 1
    have hQ : (newtonQuartic1 (C (150 : ℚ)⁻¹) (C (25 : ℚ)⁻¹) (a.slice X)).map i =
        newtonQuartic1 (C (150 : ℂ)⁻¹) (C (25 : ℂ)⁻¹) (a.slice X) := by
      simpa only [mapNewtonCoordinates_slice,coe_mapRingHom,Polynomial.map_C,map_X,map_inv₀,map_ofNat]
        using map_newtonQuartic1 (mapRingHom i) (C (150 : ℚ)⁻¹) (C (25 : ℚ)⁻¹) (a.slice X)
    change (edge1 ℚ a).map i = edge1 ℂ a
    simp only [edge1,Polynomial.map_sub,Polynomial.map_C,h,hQ]

private theorem faceFamily_equal {F G : NewtonFaceFamily ℂ} (hc : F.cubic = G.cubic)
    (hd : F.constant = G.constant) (hf : F.quartic = G.quartic) : F = G := by
  cases F
  cases G
  cases hc
  cases hd
  cases hf
  rfl

theorem witness_complex_checkedFace_eq
    (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
    (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
    (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0) :
    configurationNewtonAtPoint (witnessRows ℂ) 8 h₀ h₁ hA hdet = checkedFaceCoefficients ℂ := by
  let i := Rat.castHom ℂ
  have hMap : configurationNewtonFaces.map (i.comp witnessFrameEvaluation) =
      (configurationNewtonFaces.map witnessFrameEvaluation).map i := by
    refine faceFamily_equal ?_ ?_ ?_
    · rfl
    · rfl
    · funext j a
      exact (Polynomial.map_map _ _ _).symm
  rw [configurationNewtonAtPoint,witness_complex_frameEvaluation,hMap,configurationNewtonFaces_specialize_witness]
  exact faceFamily_equal (funext checkedFaceCoefficients_cast_cubic)
    (funext checkedFaceCoefficients_cast_constant) (funext fun j => funext (checkedFaceCoefficients_cast_quartic j))

#print axioms witness_complex_checkedFace_eq

end
end Mumford.CubicPlaneConfiguration
