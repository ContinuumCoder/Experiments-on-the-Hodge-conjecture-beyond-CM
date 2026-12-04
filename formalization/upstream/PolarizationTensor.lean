import OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.RationalBilinearConjugation
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Projection

/-! The inverse of the weight-one polarization is a rational tensor whose
complexification lies in the two mixed Hodge types. -/

namespace Mumford.PolarizationTensor

open OAI.AlgebraicGeometry.ComplexMultiplication
open WeightOne.CM
open scoped TensorProduct

noncomputable section

section Contraction

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

def contract (P : LinearMap.BilinForm k V) : V ⊗[k] V →ₗ[k] Module.End k V :=
  (dualTensorHom k V V).comp (TensorProduct.map P LinearMap.id)

@[simp] theorem contract_tmul (P : LinearMap.BilinForm k V) (a b v : V) :
    contract P (a ⊗ₜ[k] b) v = P a v • b := rfl

variable [FiniteDimensional k V]

def contractEquiv (P : LinearMap.BilinForm k V) (hP : P.Nondegenerate) :
    V ⊗[k] V ≃ₗ[k] Module.End k V :=
  (TensorProduct.congr (P.toDual hP) (LinearEquiv.refl k V)).trans (dualTensorHomEquiv k V V)

theorem contractEquiv_eq (P : LinearMap.BilinForm k V) (hP : P.Nondegenerate) :
    (contractEquiv P hP).toLinearMap = contract P := rfl

/-- The inverse tensor for the polarization, characterized by its contraction. -/
def inverseTensor (P : LinearMap.BilinForm k V) (hP : P.Nondegenerate) : V ⊗[k] V :=
  (contractEquiv P hP).symm LinearMap.id

theorem contract_inverse (P : LinearMap.BilinForm k V) (hP : P.Nondegenerate) :
    contract P (inverseTensor P hP) = LinearMap.id :=
  (contractEquiv P hP).apply_symm_apply _

theorem inverseTensor_ne_zero [Nontrivial V] (P : LinearMap.BilinForm k V) (hP : P.Nondegenerate) :
    inverseTensor P hP ≠ 0 := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hz := contract_inverse P hP
  rw [h, map_zero] at hz
  exact hv (DFunLike.congr_fun hz v).symm

/-- Twisting the first factor by an endomorphism agrees with twisting the
second by its adjoint on the inverse polarization tensor. -/
theorem inverseTensor_adjoint_twist (P : LinearMap.BilinForm k V) (hP : P.Nondegenerate)
    (f g : Module.End k V) (h : ∀ x y, P (f x) y = P x (g y)) :
    TensorProduct.map f LinearMap.id (inverseTensor P hP) =
      TensorProduct.map LinearMap.id g (inverseTensor P hP) := by
  apply (contractEquiv P hP).injective
  change contract P _ = contract P _
  apply LinearMap.ext
  intro v
  have h₁ (z : V ⊗[k] V) : contract P (TensorProduct.map f LinearMap.id z) v = contract P z (g v) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul x y => simp [h]
  have h₂ (z : V ⊗[k] V) : contract P (TensorProduct.map LinearMap.id g z) v = g (contract P z v) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul x y => simp
  rw [h₁, h₂, contract_inverse, LinearMap.id_apply, LinearMap.id_apply]

end Contraction

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

def complexify : V ⊗[ℚ] V →ₗ[ℚ] Complexification V ⊗[ℂ] Complexification V :=
  ((TensorProduct.AlgebraTensorModule.distribBaseChange ℚ ℂ V V).toLinearMap.restrictScalars ℚ).comp
    (TensorProduct.mk ℚ ℂ (V ⊗[ℚ] V) 1)

@[simp] theorem complexify_tmul (a b : V) :
    complexify (a ⊗ₜ[ℚ] b) = (1 ⊗ₜ[ℚ] a) ⊗ₜ[ℂ] (1 ⊗ₜ[ℚ] b) := rfl

theorem complexify_map {W : Type*} [AddCommGroup W] [Module ℚ W]
    (f g : V →ₗ[ℚ] W) (z : V ⊗[ℚ] V) :
    complexify (TensorProduct.map f g z) =
      TensorProduct.map (f.baseChange ℂ) (g.baseChange ℂ) (complexify z) := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul x y => simp

theorem contract_complexify (P : LinearMap.BilinForm ℚ V) (z : V ⊗[ℚ] V) :
    contract (P.baseChange ℂ) (complexify z) = (contract P z).baseChange ℂ := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw, LinearMap.baseChange_add]
  | tmul a b =>
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c v => simp [LinearMap.BilinForm.baseChange_tmul, TensorProduct.smul_tmul', TensorProduct.tmul_smul]

def mixedSpan (H : WeightOneHodgeStructure V) : Submodule ℂ (Complexification V ⊗[ℂ] Complexification V) :=
  Submodule.span ℂ {z | ∃ x y, (x ∈ H.holomorphic ∧ y ∈ H.antiholomorphic ∨
    x ∈ H.antiholomorphic ∧ y ∈ H.holomorphic) ∧ x ⊗ₜ[ℂ] y = z}

private theorem contract_projection_map {W : Type*} [AddCommGroup W] [Module ℂ W]
    (P : LinearMap.BilinForm ℂ W) (f g : Module.End ℂ W)
    (h : ∀ x y, P (f x) y = P x (g y)) (z : W ⊗[ℂ] W) (v : W) :
    contract P (TensorProduct.map f f z) v = f (contract P z (g v)) := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a b => simp [h]

private theorem projected_cross_mem (H : WeightOneHodgeStructure V)
    (f g : Module.End ℂ (Complexification V))
    (hf : ∀ x y, f x ∈ H.holomorphic ∧ g y ∈ H.antiholomorphic ∨
      f x ∈ H.antiholomorphic ∧ g y ∈ H.holomorphic)
    (z : Complexification V ⊗[ℂ] Complexification V) :
    TensorProduct.map f g z ∈ mixedSpan H := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simpa only [map_add] using (mixedSpan H).add_mem ha hb
  | tmul a b =>
    rw [TensorProduct.map_tmul]
    exact Submodule.subset_span ⟨f a, g b, hf a b, rfl⟩

private theorem adjoint_projection {W : Type*} [AddCommGroup W] [Module ℂ W]
    (P : LinearMap.BilinForm ℂ W) (L M : Submodule ℂ W) (h : IsCompl L M)
    (hiL : ∀ x y, x ∈ L → y ∈ L → P x y = 0)
    (hiM : ∀ x y, x ∈ M → y ∈ M → P x y = 0) (x y : W) :
    P (L.projection M h x) y = P x (M.projection L h.symm y) := by
  let f := L.projection M h
  let g := M.projection L h.symm
  have hL (v : W) : f v ∈ L := Submodule.projection_apply_mem _ _
  have hM (v : W) : g v ∈ M := Submodule.projection_apply_mem _ _
  have he (v : W) : f v + g v = v := Submodule.projection_add_projection_eq_self h v
  calc
    P (f x) y = P (f x) (f y + g y) := congrArg (P (f x)) (he y).symm
    _ = P (f x) (g y) := by rw [map_add, hiL _ _ (hL x) (hL y), zero_add]
    _ = P (f x + g x) (g y) := by rw [map_add, LinearMap.add_apply, hiM _ _ (hM x) (hM y), add_zero]
    _ = P x (g y) := by rw [he]

/-- The inverse tensor detects the right radical after complexification. -/
theorem right_nondegenerate_after_complexification [FiniteDimensional ℚ V]
    (Q : LinearMap.BilinForm ℚ V) (hQ : Q.Nondegenerate) (x : Complexification V)
    (hx : ∀ y, Q.baseChange ℂ y x = 0) : x = 0 := by
  let z := complexify (inverseTensor Q hQ)
  have hc : contract (Q.baseChange ℂ) z = LinearMap.id := by
    rw [show z = complexify (inverseTensor Q hQ) from rfl,contract_complexify,contract_inverse,LinearMap.baseChange_id]
  have ht (s : Complexification V ⊗[ℂ] Complexification V) : contract (Q.baseChange ℂ) s x = 0 := by
    induction s using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add,LinearMap.add_apply,hu,hv,add_zero]
    | tmul u v => simp [hx]
  exact (DFunLike.congr_fun hc x).symm.trans (ht z)

/-- The actual inverse tensor has one holomorphic and one antiholomorphic
factor, by the adjoint relation between the Hodge projections. -/
theorem inverseTensor_complexify_mem_mixedSpan_of_alternating (H : WeightOneHodgeStructure V)
    (Q : LinearMap.BilinForm ℚ V) (hQ : Q.IsAlt) (hND : Q.Nondegenerate)
    (hIso : ∀ x ∈ H.holomorphic, ∀ y ∈ H.holomorphic, Q.baseChange ℂ x y = 0) :
    let : FiniteDimensional ℚ V := H.finiteDimensional
    complexify (inverseTensor Q hND) ∈ mixedSpan H := by
  let : FiniteDimensional ℚ V := H.finiteDimensional
  let P' := Q.baseChange ℂ
  let z := complexify (inverseTensor Q hND)
  let L := H.holomorphic
  let M := H.antiholomorphic
  let f := L.projection M H.complementary
  let g := M.projection L H.complementary.symm
  have hfg := Submodule.projection_add_projection_eq_id H.complementary
  have hc : contract P' z = LinearMap.id := by
    dsimp only [P', z]
    rw [contract_complexify, contract_inverse, LinearMap.baseChange_id]
  have hright (x : Complexification V) (hx : ∀ v, P' v x = 0) : x = 0 :=
    right_nondegenerate_after_complexification Q hND x hx
  have hP' : P'.Nondegenerate := by
    refine ⟨fun x hx => hright x ?_, fun x hx => hright x hx⟩
    intro v
    exact (HodgeComparison.RationalBilinearConjugation.CM.Construction.rationalAlternating_baseChange_skew
      Q hQ v x).trans (by rw [hx v, neg_zero])
  have hiL (x y : Complexification V) (hx : x ∈ L) (hy : y ∈ L) : P' x y = 0 :=
    hIso x hx y hy
  have hiM (x y : Complexification V) (hx : x ∈ M) (hy : y ∈ M) : P' x y = 0 := by
    have he := HodgeComparison.RationalBilinearConjugation.CM.Construction.rationalBilinear_baseChange_conjugate
      Q (coefficientConjugation V x) (coefficientConjugation V y)
    rw [coefficientConjugation_involutive, coefficientConjugation_involutive] at he
    rw [← he, hIso _ ((H.conjugate_mem _).mp (by simpa using hx))
      _ ((H.conjugate_mem _).mp (by simpa using hy)), star_zero]
  have ha : ∀ x y, P' (f x) y = P' x (g y) := adjoint_projection P' L M H.complementary hiL hiM
  have hb : ∀ x y, P' (g x) y = P' x (f y) := adjoint_projection P' M L H.complementary.symm hiM hiL
  have hff : TensorProduct.map f f z = 0 := by
    apply (contractEquiv P' hP').injective
    change contract P' _ = contract P' 0
    apply LinearMap.ext
    intro v
    rw [contract_projection_map P' f g ha, hc, LinearMap.id_apply, map_zero, LinearMap.zero_apply]
    exact Submodule.projection_apply_of_mem_right _ (Submodule.projection_apply_mem _ _)
  have hgg : TensorProduct.map g g z = 0 := by
    apply (contractEquiv P' hP').injective
    change contract P' _ = contract P' 0
    apply LinearMap.ext
    intro v
    rw [contract_projection_map P' g f hb, hc, LinearMap.id_apply, map_zero, LinearMap.zero_apply]
    exact Submodule.projection_apply_of_mem_right _ (Submodule.projection_apply_mem _ _)
  change z ∈ mixedSpan H
  have hsum : z = TensorProduct.map f g z + TensorProduct.map g f z := by
    calc
      z = TensorProduct.map LinearMap.id LinearMap.id z := by simp
      _ = TensorProduct.map (f + g) (f + g) z := by rw [hfg]
      _ = TensorProduct.map f g z + TensorProduct.map g f z := by
        simp only [TensorProduct.map_add_left, TensorProduct.map_add_right, LinearMap.add_apply,
          hff, hgg, zero_add, add_zero]
        exact add_comm _ _
  rw [hsum]
  exact (mixedSpan H).add_mem (projected_cross_mem H f g (fun x y => Or.inl
    ⟨Submodule.projection_apply_mem _ _, Submodule.projection_apply_mem _ _⟩) z)
    (projected_cross_mem H g f (fun x y => Or.inr
      ⟨Submodule.projection_apply_mem _ _, Submodule.projection_apply_mem _ _⟩) z)

theorem inverseTensor_complexify_mem_mixedSpan (H : WeightOneHodgeStructure V)
    (P : CM.Polarization.WeightOnePolarization H) :
    let : FiniteDimensional ℚ V := H.finiteDimensional
    complexify (inverseTensor P.form P.nondegenerate) ∈ mixedSpan H :=
  inverseTensor_complexify_mem_mixedSpan_of_alternating H P.form P.alternating
    P.nondegenerate P.holomorphic_isotropic

#print axioms contract_inverse
#print axioms inverseTensor_adjoint_twist
#print axioms inverseTensor_complexify_mem_mixedSpan

end

end Mumford.PolarizationTensor
