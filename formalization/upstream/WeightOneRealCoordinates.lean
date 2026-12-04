import MumfordUpstream.MumfordHodgeGroupAction

/-! # Conjugation of actual weight-one Hodge matrices -/

namespace Mumford.HodgeCircle

open Module OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM
open scoped TensorProduct

noncomputable section

variable {U ι : Type*} [AddCommGroup U] [Module ℚ U]

theorem coefficientConjugation_smul (a : ℂ) (v : Complexification U) :
    coefficientConjugation U (a • v) = star a • coefficientConjugation U v := by
  induction v using TensorProduct.inductionOn with
  | tmul z u => simp [TensorProduct.smul_tmul', smul_eq_mul]
  | add v w hv hw => simp [smul_add, hv, hw]

theorem baseChange_repr_coefficientConjugation (b₀ : Basis ι ℚ U)
    (v : Complexification U) (i : ι) :
    (b₀.baseChange ℂ).repr (coefficientConjugation U v) i =
      star ((b₀.baseChange ℂ).repr v i) := by
  induction v using TensorProduct.inductionOn with
  | tmul z u => simp [Basis.baseChange_repr_tmul]
  | add v w hv hw => simp [hv, hw]

private theorem conjugate_sign (H : WeightOneHodgeStructure U) (ε : Bool)
    (v : Complexification U) (hv : v ∈ H.signSubspace ε) :
    coefficientConjugation U v ∈ H.signSubspace (!ε) := by
  cases ε
  · change v ∈ H.antiholomorphic at hv
    exact (H.conjugate_mem _).mp (by simpa using hv)
  · exact (H.conjugate_mem _).mpr hv

/-- In actual weight one, coefficient conjugation interchanges the two
Hodge summands. A real parameter is therefore inverted. -/
theorem weightOneAction_real_parameter (H : WeightOneHodgeStructure U)
    (z : ℂˣ) (hz : star (z : ℂ) = (z : ℂ)) (v : Complexification U) :
    coefficientConjugation U (weightOneAction H z v) =
      weightOneAction H z⁻¹ (coefficientConjugation U v) := by
  have hS : v ∈ H.holomorphic ⊔ H.antiholomorphic := by
    rw [H.complementary.sup_eq_top]
    trivial
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hS
  rw [map_add, map_add, map_add, map_add]
  congr 1
  · rw [weightOneAction_of_type H z true x hx, coefficientConjugation_smul,
      weightOneAction_of_type H z⁻¹ false _ (conjugate_sign H true x hx)]
    simp [SignSwitch.CM.signValue, hz]
  · rw [weightOneAction_of_type H z false y hy, coefficientConjugation_smul,
      weightOneAction_of_type H z⁻¹ true _ (conjugate_sign H false y hy)]
    simp [SignSwitch.CM.signValue, hz]

/-- In a rational basis, conjugating every coefficient of the actual
Hodge torus at a real parameter gives the torus at the inverse parameter. -/
theorem weightOneAction_real_parameter_matrix (H : WeightOneHodgeStructure U)
    (b₀ : Basis ι ℚ U) (z : ℂˣ) (hz : star (z : ℂ) = (z : ℂ)) (i j : ι) :
    endomorphismMatrix (b₀.baseChange ℂ) (weightOneAction H z⁻¹) i j =
      star (endomorphismMatrix (b₀.baseChange ℂ) (weightOneAction H z) i j) := by
  unfold endomorphismMatrix
  rw [← baseChange_repr_coefficientConjugation, weightOneAction_real_parameter H z hz]
  congr 2
  rw [Basis.baseChange_apply, coefficientConjugation_tmul, star_one]

#print axioms weightOneAction_real_parameter_matrix

end

end Mumford.HodgeCircle
