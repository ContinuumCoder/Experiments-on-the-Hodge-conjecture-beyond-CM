import MumfordUpstream.WeightOneRealCoordinates
import OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.RationalBilinearConjugation
import OAI.AlgebraicGeometry.ComplexMultiplication.CM.Polarization

/-! # The rational polarization adjoint on actual Hodge eigenlines -/

namespace Mumford.HodgeCircle

open Module OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM
open HodgeComparison.RationalBilinearConjugation.CM.Construction
open scoped TensorProduct

noncomputable section

variable {U : Type*} [AddCommGroup U] [Module ℚ U]

/-- The rational adjoint with respect to the given weight-one
polarization, constructed from its nondegenerate duality. -/
def polarizationAdjoint {H : WeightOneHodgeStructure U} (P : CM.Polarization.WeightOnePolarization H)
    (T : Module.End ℚ U) : Module.End ℚ U :=
  let := H.finiteDimensional
  let e := P.form.flip.toDual P.nondegenerate.flip
  e.symm.toLinearMap.comp ((Module.Dual.transpose T).comp e.toLinearMap)

theorem polarizationAdjoint_eq {H : WeightOneHodgeStructure U} (P : CM.Polarization.WeightOnePolarization H)
    (T : Module.End ℚ U) (x y : U) : P.form (T x) y = P.form x (polarizationAdjoint P T y) := by
  let := H.finiteDimensional
  let e := P.form.flip.toDual P.nondegenerate.flip
  have h := congrArg (fun f : Module.Dual ℚ U => f x)
    (e.apply_symm_apply ((Module.Dual.transpose T) (e y)))
  exact h.symm

/-- The adjoint relation is unchanged on the genuine complexification. -/
theorem polarizationAdjoint_complex_eq {H : WeightOneHodgeStructure U} (P : CM.Polarization.WeightOnePolarization H)
    (T : Module.End ℚ U) (x y : Complexification U) :
    P.form.baseChange ℂ (T.baseChange ℂ x) y =
      P.form.baseChange ℂ x ((polarizationAdjoint P T).baseChange ℂ y) := by
  induction x using TensorProduct.inductionOn with
  | add z w hz hw => simp [hz, hw, LinearMap.add_apply]
  | tmul z u =>
    induction y using TensorProduct.inductionOn with
    | add v w hv hw => simp only [map_add, hv, hw]
    | tmul w v => simp [LinearMap.BilinForm.baseChange_tmul, polarizationAdjoint_eq]

private theorem polarization_hodge_line_nonzero {H : WeightOneHodgeStructure U}
    (P : CM.Polarization.WeightOnePolarization H) (ε : Bool) (v : Complexification U)
    (hv : v ∈ H.signSubspace ε) (hn : v ≠ 0) :
    P.form.baseChange ℂ v (coefficientConjugation U v) ≠ 0 := by
  intro he
  cases ε
  · change v ∈ H.antiholomorphic at hv
    let w := coefficientConjugation U v
    have hw : w ∈ H.holomorphic := (H.conjugate_mem _).mp (by simpa [w] using hv)
    have hne : w ≠ 0 := fun hz => hn (by
      simpa [w] using congrArg (coefficientConjugation U) hz)
    have hP := P.hodge_positive w hw hne
    have hSkew := rationalAlternating_baseChange_skew P.form P.alternating v w
    change P.form.baseChange ℂ v w = 0 at he
    rw [he] at hSkew
    have hz : P.form.baseChange ℂ w v = 0 := neg_eq_zero.mp hSkew.symm
    have hwv : coefficientConjugation U w = v := coefficientConjugation_involutive U v
    rw [hwv, hz, mul_zero, Complex.zero_re] at hP
    exact (lt_irrefl 0) hP
  · have hP := P.hodge_positive v hv hn
    rw [he, mul_zero, Complex.zero_re] at hP
    exact (lt_irrefl 0) hP

/-- On any nonzero line of a definite Hodge type, two rational adjoint
eigenvalues are complex conjugates. This applies to the diagonalized
centralizer of the transported Mumford tori. -/
theorem polarizationAdjoint_eigenvalue_conjugate {H : WeightOneHodgeStructure U}
    (P : CM.Polarization.WeightOnePolarization H) (T : Module.End ℚ U)
    (ε : Bool) (v : Complexification U) (hv : v ∈ H.signSubspace ε) (hn : v ≠ 0) (a b : ℂ)
    (ha : T.baseChange ℂ v = a • v) (hb : (polarizationAdjoint P T).baseChange ℂ v = b • v) :
    a = star b := by
  have h := polarizationAdjoint_complex_eq P T v (coefficientConjugation U v)
  rw [ha, baseChange_coefficientConjugation, hb, coefficientConjugation_smul] at h
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  exact mul_right_cancel₀ (polarization_hodge_line_nonzero P ε v hv hn) h

#print axioms polarizationAdjoint_eigenvalue_conjugate

private theorem anti_isotropic {H : WeightOneHodgeStructure U} (P : CM.Polarization.WeightOnePolarization H)
    (u v : Complexification U) (hu : u ∈ H.antiholomorphic) (hv : v ∈ H.antiholomorphic) :
    P.form.baseChange ℂ u v = 0 := by
  have hu' : coefficientConjugation U u ∈ H.holomorphic := (H.conjugate_mem _).mp (by simpa using hu)
  have hv' : coefficientConjugation U v ∈ H.holomorphic := (H.conjugate_mem _).mp (by simpa using hv)
  have h := rationalBilinear_baseChange_conjugate P.form (coefficientConjugation U u) (coefficientConjugation U v)
  rw [coefficientConjugation_involutive, coefficientConjugation_involutive,
    P.holomorphic_isotropic _ hu' _ hv', star_zero] at h
  exact h.symm

/-- The complexified Hodge circle preserves the actual rational weight-one
polarization. The two same-type terms vanish and the mixed weights cancel. -/
theorem hodgeCircle_preserves_polarization {H : WeightOneHodgeStructure U}
    (P : CM.Polarization.WeightOnePolarization H) (z : ℂˣ) (v w : Complexification U) :
    P.form.baseChange ℂ (weightOneEquiv H z v) (weightOneEquiv H z w) = P.form.baseChange ℂ v w := by
  let B := P.form.baseChange ℂ
  have hTyped (e f : Bool) (x y : Complexification U) (hx : x ∈ H.signSubspace e)
      (hy : y ∈ H.signSubspace f) : B (weightOneAction H z x) (weightOneAction H z y) = B x y := by
    rw [weightOneAction_of_type H z e x hx, weightOneAction_of_type H z f y hy]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc]
    cases e <;> cases f
    · have hi : B x y = 0 := anti_isotropic P x y hx hy
      rw [hi, mul_zero]
    · simp [SignSwitch.CM.signValue]
    · simp [SignSwitch.CM.signValue]
    · have hi : B x y = 0 := P.holomorphic_isotropic x hx y hy
      rw [hi, mul_zero]
  have hs (x : Complexification U) : x ∈ H.holomorphic ⊔ H.antiholomorphic := by
    rw [H.complementary.sup_eq_top]
    trivial
  obtain ⟨u, hu, u', hu', rfl⟩ := Submodule.mem_sup.mp (hs v)
  obtain ⟨v, hv, v', hv', rfl⟩ := Submodule.mem_sup.mp (hs w)
  change B (weightOneAction H z (u + u')) (weightOneAction H z (v + v')) = B (u + u') (v + v')
  simp only [map_add, LinearMap.add_apply, hTyped true true u v hu hv, hTyped false true u' v hu' hv,
    hTyped true false u v' hu hv', hTyped false false u' v' hu' hv']

#print axioms hodgeCircle_preserves_polarization

end

end Mumford.HodgeCircle
