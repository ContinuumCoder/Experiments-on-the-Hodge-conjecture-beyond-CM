import OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.PolarizationFromPositiveForm
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Finite products of polarized rational Hodge structures of weight one -/

namespace Mumford.Betti

open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM
open HodgeComparison.PolarizationFromPositiveForm.CM.Construction
open scoped TensorProduct

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
  {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]

private abbrev coordinates := TensorProduct.piRight ℚ ℂ ℂ V

theorem weightOneProduct_coordinate (x : Complexification (∀ i, V i)) (i : I) :
    coordinates x i = (LinearMap.proj i : (∀ j, V j) →ₗ[ℚ] V i).baseChange ℂ x := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => rfl
  | add x y hx hy => simp only [map_add,Pi.add_apply,hx,hy]

private theorem coordinates_conjugation (x : Complexification (∀ i, V i)) (i : I) :
    coordinates (coefficientConjugation (∀ i, V i) x) i =
      coefficientConjugation (V i) (coordinates x i) := by
  rw [weightOneProduct_coordinate,baseChange_coefficientConjugation,weightOneProduct_coordinate]

private def holomorphic (H : ∀ i, WeightOneHodgeStructure (V i)) :
    Submodule ℂ (Complexification (∀ i, V i)) :=
  (Submodule.pi Set.univ fun i => (H i).holomorphic).comap (coordinates (V := V)).toLinearMap

private def antiholomorphic (H : ∀ i, WeightOneHodgeStructure (V i)) :
    Submodule ℂ (Complexification (∀ i, V i)) :=
  (Submodule.pi Set.univ fun i => (H i).antiholomorphic).comap (coordinates (V := V)).toLinearMap

private theorem mem_componentwise (P : ∀ i, Submodule ℂ (Complexification (V i)))
    (x : Complexification (∀ i, V i)) :
    x ∈ (Submodule.pi Set.univ P).comap (coordinates (V := V)).toLinearMap ↔ ∀ i, coordinates x i ∈ P i := by
  change (∀ i ∈ (Set.univ : Set I), coordinates x i ∈ P i) ↔ _
  simp

/-- Coefficient extension commutes with the finite product, so both
Hodge subspaces are the componentwise products of the constituent types. -/
def weightOneFiniteProduct (H : ∀ i, WeightOneHodgeStructure (V i)) :
    WeightOneHodgeStructure (∀ i, V i) where
  finiteDimensional := by
    letI (i : I) : FiniteDimensional ℚ (V i) := (H i).finiteDimensional
    infer_instance
  holomorphic := holomorphic H
  antiholomorphic := antiholomorphic H
  complementary := by
    refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩
    · intro x hx hy
      apply coordinates.injective
      ext i
      change coordinates x i = _
      rw [map_zero,Pi.zero_apply]
      exact (Submodule.disjoint_def.mp (H i).complementary.disjoint) _
        ((mem_componentwise _ x).mp hx i) ((mem_componentwise _ x).mp hy i)
    · apply top_unique
      intro x _
      have hx (i : I) : coordinates x i ∈ (H i).holomorphic ⊔ (H i).antiholomorphic := by
        rw [(H i).complementary.sup_eq_top]
        exact Submodule.mem_top
      choose a ha b hb he using fun i => Submodule.mem_sup.mp (hx i)
      refine Submodule.mem_sup.mpr ⟨coordinates.symm a,?_,coordinates.symm b,?_,?_⟩
      · apply (mem_componentwise _ _).mpr
        simpa only [LinearEquiv.apply_symm_apply] using ha
      · apply (mem_componentwise _ _).mpr
        simpa only [LinearEquiv.apply_symm_apply] using hb
      · apply coordinates.injective
        rw [map_add,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
        exact funext he
  conjugate_mem := by
    intro x
    apply (mem_componentwise _ _).trans
    apply Iff.trans ?_ (mem_componentwise _ _).symm
    exact forall_congr' fun i => by
      rw [coordinates_conjugation]
      exact (H i).conjugate_mem (coordinates x i)

theorem weightOneFiniteProduct_mem_holomorphic (H : ∀ i, WeightOneHodgeStructure (V i))
    (x : Complexification (∀ i, V i)) :
    x ∈ (weightOneFiniteProduct H).holomorphic ↔ ∀ i,
      (LinearMap.proj i).baseChange ℂ x ∈ (H i).holomorphic := by
  exact (mem_componentwise _ _).trans (forall_congr' fun i => by rw [weightOneProduct_coordinate])

/-- The inclusion of a factor preserves the actual Hodge grading. -/
theorem weightOneFiniteProduct_single_isHodgeMap (H : ∀ i, WeightOneHodgeStructure (V i)) (i : I) :
    IsHodgeMap (H i) (weightOneFiniteProduct H) (LinearMap.single ℚ V i) := by
  intro x hx
  apply (weightOneFiniteProduct_mem_holomorphic H _).mpr
  intro j
  rw [← LinearMap.comp_apply,← LinearMap.baseChange_comp]
  by_cases h : j = i
  · subst j
    rw [LinearMap.proj_comp_single_same,LinearMap.baseChange_id,LinearMap.id_apply]
    exact hx
  · rw [LinearMap.proj_comp_single_ne ℚ V j i h,LinearMap.baseChange_zero,LinearMap.zero_apply]
    exact (H j).holomorphic.zero_mem

private def sumForm (P : ∀ i, LinearMap.BilinForm ℚ (V i)) : LinearMap.BilinForm ℚ (∀ i, V i) :=
  ∑ i, (P i).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

private theorem sumForm_baseChange (P : ∀ i, LinearMap.BilinForm ℚ (V i))
    (x y : Complexification (∀ i, V i)) :
    (sumForm P).baseChange ℂ x y = ∑ i, (P i).baseChange ℂ (coordinates x i) (coordinates y i) := by
  induction x using TensorProduct.inductionOn with
  | tmul a u =>
    induction y using TensorProduct.inductionOn with
    | tmul b v =>
      simp only [LinearMap.BilinForm.baseChange_tmul,TensorProduct.piRight_apply,
        TensorProduct.piRightHom_tmul,sumForm,LinearMap.sum_apply,LinearMap.compl₁₂_apply,
        LinearMap.proj_apply,Finset.sum_smul]
    | add y z hy hz =>
      simp only [map_add,Pi.add_apply,Finset.sum_add_distrib,hy,hz]
  | add x z hx hz =>
    simp only [map_add,Pi.add_apply,LinearMap.add_apply,Finset.sum_add_distrib,hx,hz]

/-- The sum of the factor forms polarizes the finite product. -/
def finiteProductWeightOnePolarization (H : ∀ i, WeightOneHodgeStructure (V i))
    (P : ∀ i, CM.Polarization.WeightOnePolarization (H i)) :
    CM.Polarization.WeightOnePolarization (weightOneFiniteProduct H) :=
  weightOnePolarizationOfPositive _ (sumForm fun i => (P i).form)
    (by
      intro x
      simp only [sumForm,LinearMap.sum_apply,LinearMap.compl₁₂_apply,LinearMap.proj_apply]
      exact Finset.sum_eq_zero fun i _ => (P i).alternating (x i))
    (by
      intro x hx y hy
      rw [sumForm_baseChange]
      exact Finset.sum_eq_zero fun i _ => (P i).holomorphic_isotropic _
        ((mem_componentwise _ _).mp hx i) _ ((mem_componentwise _ _).mp hy i))
    (by
      intro x hx hn
      have hex : ∃ i, coordinates x i ≠ 0 := by
        contrapose! hn
        apply coordinates.injective
        rw [map_zero]
        exact funext hn
      have hpos (i : I) (hi : coordinates x i ≠ 0) :
          0 < (Complex.I * (P i).form.baseChange ℂ
            (coordinates x i) (coefficientConjugation (V i) (coordinates x i))).re :=
        (P i).hodge_positive _ ((mem_componentwise _ _).mp hx i) hi
      rw [sumForm_baseChange,Finset.mul_sum]
      simp only [coordinates_conjugation]
      change 0 < Complex.reCLM (∑ i, Complex.I * (P i).form.baseChange ℂ
        (coordinates x i) (coefficientConjugation (V i) (coordinates x i)))
      rw [map_sum]
      obtain ⟨i,hi⟩ := hex
      refine Finset.sum_pos' (fun j _ => ?_) ⟨i,Finset.mem_univ _,hpos i hi⟩
      by_cases hj : coordinates x j = 0
      · simp [hj]
      · exact (hpos j hj).le)

#print axioms weightOneFiniteProduct
#print axioms finiteProductWeightOnePolarization

end

end Mumford.Betti
