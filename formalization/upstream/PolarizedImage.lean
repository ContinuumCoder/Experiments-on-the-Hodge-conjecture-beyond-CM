import OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.RiemannForm
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! # Nondegeneracy on the image of a weight-one Hodge map -/

namespace Mumford

open OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.WeightOne.CM
open OAI.AlgebraicGeometry.HodgeConjecture.CMVariety.RiemannForm.CM.Abelian
open scoped TensorProduct

/-- The radical of the restriction of a polarization to the image of a
weight-one Hodge map is zero. -/
theorem polarization_nondegenerate_on_hodge_image
    {U V : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
    (H : WeightOneHodgeStructure V) (K : WeightOneHodgeStructure U)
    (P : CM.Polarization.WeightOnePolarization K) (δ : V →ₗ[ℚ] U)
    (hδ : IsHodgeMap H K δ) (x : V) (horthogonal : ∀ y : V, P.form (δ x) (δ y) = 0) :
    δ x = 0 := by
  have hcomplex (z : Complexification V) :
      P.form.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] δ x) (δ.baseChange ℂ z) = 0 := by
    induction z using TensorProduct.inductionOn with
    | tmul a y => simp [LinearMap.BilinForm.baseChange_tmul, horthogonal y]
    | add y z hy hz => simp [hy, hz]
  let t := (1 : ℂ) ⊗ₜ[ℚ] x
  have hmem : t ∈ H.holomorphic ⊔ H.antiholomorphic := by
    rw [H.complementary.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hmem
  have hsum : (1 : ℂ) ⊗ₜ[ℚ] δ x = δ.baseChange ℂ u + δ.baseChange ℂ v := by
    simpa [t] using (congrArg (δ.baseChange ℂ) huv).symm
  have hdu := hδ u hu
  have hdv := hδ.map_antiholomorphic hv
  have hiso : P.form.baseChange ℂ (δ.baseChange ℂ v) (coefficientConjugation U (δ.baseChange ℂ u)) = 0 :=
    antiholomorphic_isotropic P ⟨_, hdv⟩ ⟨_, (K.conjugate_mem _).mpr hdu⟩
  have hzero := hcomplex (coefficientConjugation V u)
  rw [baseChange_coefficientConjugation, hsum, map_add, LinearMap.add_apply, hiso, add_zero] at hzero
  have hd0 : δ.baseChange ℂ u = 0 := by
    by_contra hn
    have hpos := P.hodge_positive (δ.baseChange ℂ u) hdu hn
    rw [hzero, mul_zero, Complex.zero_re] at hpos
    exact (lt_irrefl 0) hpos
  have hanti : (1 : ℂ) ⊗ₜ[ℚ] δ x ∈ K.antiholomorphic := by
    simpa only [hsum, hd0, zero_add] using hdv
  have hhol : (1 : ℂ) ⊗ₜ[ℚ] δ x ∈ K.holomorphic := by
    apply (K.conjugate_mem _).mp
    simpa using hanti
  have hz := (Submodule.disjoint_def.mp K.complementary.disjoint) _ hhol hanti
  exact (Module.FaithfullyFlat.one_tmul_eq_zero_iff ℚ U (δ x)).mp hz

/-- The adjoint for polarized weight-one structures is a Hodge map whenever
the original map is. -/
theorem isHodgeMap_of_polarization_adjoint
    {U V : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
    (K : WeightOneHodgeStructure U) (H : WeightOneHodgeStructure V)
    (PU : CM.Polarization.WeightOnePolarization K) (PV : CM.Polarization.WeightOnePolarization H)
    (Γ : U →ₗ[ℚ] V) (Δ : V →ₗ[ℚ] U)
    (hΓ : IsHodgeMap K H Γ) (hadj : ∀ u v, PV.form (Γ u) v = PU.form u (Δ v)) :
    IsHodgeMap H K Δ := by
  have adjointComplex (x : Complexification U) (y : Complexification V) :
      PV.form.baseChange ℂ (Γ.baseChange ℂ x) y = PU.form.baseChange ℂ x (Δ.baseChange ℂ y) := by
    induction x using TensorProduct.inductionOn with
    | tmul a u =>
      induction y using TensorProduct.inductionOn with
      | tmul b v => simp [LinearMap.BilinForm.baseChange_tmul, hadj u v]
      | add y z hy hz => simp only [map_add, hy, hz]
    | add x z hx hz => simp [hx, hz, LinearMap.add_apply]
  intro v hv
  have hd : Δ.baseChange ℂ v ∈ K.holomorphic ⊔ K.antiholomorphic := by
    rw [K.complementary.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨u, hu, w, hw, huvw⟩ := Submodule.mem_sup.mp hd
  let y := coefficientConjugation U w
  have hy : y ∈ K.holomorphic := (K.conjugate_mem _).mp (by simpa [y] using hw)
  have heq := (adjointComplex y v).symm
  rw [PV.holomorphic_isotropic _ (hΓ y hy) _ hv, ← huvw, map_add,
    PU.holomorphic_isotropic _ hy _ hu, zero_add] at heq
  have hz : y = 0 := by
    by_contra hn
    have hpos := PU.hodge_positive y hy hn
    have hconj : coefficientConjugation U y = w := coefficientConjugation_involutive _ _
    rw [hconj, heq, mul_zero, Complex.zero_re] at hpos
    exact (lt_irrefl 0) hpos
  have hwz : w = 0 := by
    calc
      w = coefficientConjugation U y := (coefficientConjugation_involutive _ _).symm
      _ = 0 := by rw [hz, map_zero]
  rw [← huvw, hwz, add_zero]
  exact hu

private theorem isHodgeMap_power {U : Type*} [AddCommGroup U] [Module ℚ U]
    (H : WeightOneHodgeStructure U) (T : Module.End ℚ U) (hT : IsHodgeMap H H T) (n : ℕ) :
    IsHodgeMap H H (T ^ n) := by
  induction n with
  | zero => simpa only [pow_zero, Module.End.one_eq_id] using isHodgeMap_id H
  | succ n ih =>
    rw [pow_succ]
    exact ih.comp hT

/-- Polynomial evaluation preserves the Hodge property of a weight-one
endomorphism. -/
theorem isHodgeMap_polynomial {U : Type*} [AddCommGroup U] [Module ℚ U]
    (H : WeightOneHodgeStructure U) (T : Module.End ℚ U) (hT : IsHodgeMap H H T)
    (P : Polynomial ℚ) : IsHodgeMap H H (Polynomial.aeval T P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    intro x hx
    rw [map_add, LinearMap.baseChange_add, LinearMap.add_apply]
    exact H.holomorphic.add_mem (hp x hx) (hq x hx)
  | monomial n a =>
    intro x hx
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.baseChange_smul, LinearMap.smul_apply]
    exact Submodule.smul_of_tower_mem H.holomorphic a (isHodgeMap_power H T hT n x hx)

#print axioms polarization_nondegenerate_on_hodge_image
#print axioms isHodgeMap_of_polarization_adjoint
#print axioms isHodgeMap_polynomial

end Mumford
