import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Kaehler.Basic
import Mumford.ProjectiveVolumeContraction

/-! # Exterior Kähler forms from projective volume contraction -/

namespace Mumford.ProjectiveExteriorContraction

open Set Set.powersetCard
open ProjectiveVolumeContraction

noncomputable section

variable (R : Type*) [CommRing R] {A : Type*} [CommRing A] [Algebra R A]

/-- The contraction of the projective coordinate volume by a representative
of the Euler quotient, as an element of the third exterior power of
Kähler differentials. -/
def coordinateContraction (x v : Fin 5 → A) (i : Fin 5) : ⋀[A]^3 Ω[A⁄R] :=
  ∑ j : Fin 4, ((-1 : A) ^ (i.val + j.val) *
      (v (i.succAbove j) - x (i.succAbove j) * v i)) •
    exteriorPower.ιMulti A 3
      (fun a => KaehlerDifferential.D R A (x (i.succAbove (j.succAbove a))))

theorem coordinateContraction_smul (x v : Fin 5 → A) (i : Fin 5) (a : A) :
    coordinateContraction R x (a • v) i = a • coordinateContraction R x v i := by
  unfold coordinateContraction
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  congr 1
  ring

theorem coordinateContraction_add (x v w : Fin 5 → A) (i : Fin 5) :
    coordinateContraction R x (v + w) i =
      coordinateContraction R x v i + coordinateContraction R x w i := by
  unfold coordinateContraction
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← add_smul]
  congr 1
  simp only [Pi.add_apply]
  ring

def coordinateContractionLinear (x : Fin 5 → A) (i : Fin 5) :
    (Fin 5 → A) →ₗ[A] ⋀[A]^3 Ω[A⁄R] where
  toFun v := coordinateContraction R x v i
  map_add' v w := coordinateContraction_add R x v w i
  map_smul' a v := coordinateContraction_smul R x v i a

/-- The five columns give the contraction of any representative. -/
theorem coordinateContraction_eq_columns (x v : Fin 5 → A) (i : Fin 5) :
    coordinateContraction R x v i =
      ∑ j : Fin 5, v j • coordinateContraction R x (Pi.single j 1) i := by
  have hv : (∑ j : Fin 5, v j • Pi.single j 1) = v := by
    simpa only [Pi.basisFun_equivFun, LinearEquiv.refl_apply, Pi.basisFun_apply] using
      (Pi.basisFun A (Fin 5)).sum_equivFun v
  change coordinateContractionLinear R x i v = _
  calc
    _ = coordinateContractionLinear R x i (∑ j : Fin 5, v j • Pi.single j 1) :=
      congrArg (coordinateContractionLinear R x i) hv.symm
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      exact (coordinateContractionLinear R x i).map_smul (v j) (Pi.single j 1)

theorem coordinateContraction_radial (x : Fin 5 → A) (i : Fin 5) (hi : x i = 1) :
    coordinateContraction R x x i = 0 := by
  unfold coordinateContraction
  apply Finset.sum_eq_zero
  intro j _
  rw [hi, mul_one, sub_self, mul_zero, zero_smul]

/-- Evaluation of a three-form on three derivations. -/
def evaluation (D : Fin 3 → Derivation R A A) : ⋀[A]^3 Ω[A⁄R] →ₗ[A] A :=
  exteriorPower.pairingDual A Ω[A⁄R] 3
    (exteriorPower.ιMulti A 3 (fun q => (D q).liftKaehlerDifferential))

theorem coordinateContraction_evaluation (x v : Fin 5 → A) (i : Fin 5) (hx : x i = 1)
    (D : Fin 3 → Derivation R A A) :
    evaluation R D (coordinateContraction R x v i) =
      volume x v (fun j => D 0 (x j)) (fun j => D 1 (x j)) (fun j => D 2 (x j)) := by
  have hd (t : Fin 3) : D t (x i) = 0 := by rw [hx]; simp
  rw [coordinateContraction, map_sum, volume_chart_cofactors x v _ _ _ i hx (hd 0) (hd 1) (hd 2)]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, smul_eq_mul]
  apply congrArg (fun z : A => ((-1 : A) ^ (i.val + j.val) *
    (v (i.succAbove j) - x (i.succAbove j) * v i)) * z)
  rw [evaluation, exteriorPower.pairingDual_ιMulti_ιMulti]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro a b
  change (D b).liftKaehlerDifferential (KaehlerDifferential.D R A (x (i.succAbove (j.succAbove a)))) = _
  rw [Derivation.liftKaehlerDifferential_comp_D]
  fin_cases b <;> rfl

theorem ext_of_evaluations {I : Type*} [LinearOrder I] (b : Module.Basis I A Ω[A⁄R])
    {α β : ⋀[A]^3 Ω[A⁄R]}
    (h : ∀ D : Fin 3 → Derivation R A A, evaluation R D α = evaluation R D β) : α = β := by
  apply (b.exteriorPower 3).repr.injective
  apply Finsupp.ext
  intro s
  rw [exteriorPower.basis_repr_apply, exteriorPower.basis_repr_apply]
  let f : Fin 3 → Ω[A⁄R] →ₗ[A] A := b.coord ∘ ofFinEmbEquiv.symm s
  let e := KaehlerDifferential.linearMapEquivDerivation R A (M := A)
  let D : Fin 3 → Derivation R A A := e ∘ f
  have hD : (fun q => (D q).liftKaehlerDifferential) = f := funext (fun q => e.symm_apply_apply (f q))
  simpa only [evaluation, hD, exteriorPower.ιMultiDual, exteriorPower.ιMulti_family, f] using h D

private theorem differential_reframe (x y : Fin 5 → A) (k : Fin 5) (u : Aˣ)
    (hu : (u : A) = x k) (hy : y = (↑u⁻¹ : A) • x) (D : Derivation R A A) :
    (fun j => D (y j)) = chartLift x (fun j => D (x j)) k u := by
  funext j
  have hx : x j = (u : A) * y j := by
    rw [hy, Pi.smul_apply, smul_eq_mul, ← mul_assoc, Units.mul_inv, one_mul]
  have hD : D (x j) = (u : A) * D (y j) + y j * D (x k) := by
    simpa only [D.leibniz, smul_eq_mul, hu] using congrArg D hx
  have h₁ : D (y j) = (↑u⁻¹ : A) * D (x j) -
      (↑u⁻¹ : A) * y j * D (x k) := by
    rw [hD, mul_add, ← mul_assoc (↑u⁻¹ : A) (u : A), Units.inv_mul, one_mul,
      mul_assoc (↑u⁻¹ : A) (y j), add_sub_cancel_right]
  rw [chartLift_apply, h₁, hy, Pi.smul_apply, smul_eq_mul]
  ring

/-- Changing normalized chart rescales the exterior Kähler form by the
transition of the cubic twist. -/
theorem coordinateContraction_transition {I : Type*} [LinearOrder I] (b : Module.Basis I A Ω[A⁄R])
    (x y v : Fin 5 → A) (i k : Fin 5) (u : Aˣ)
    (hi : x i = 1) (hu : (u : A) = x k) (hy : y = (↑u⁻¹ : A) • x) (a : A) :
    coordinateContraction R y ((u : A) • v + a • y) k =
      (↑u⁻¹ : A) ^ 3 • coordinateContraction R x v i := by
  have hk : y k = 1 := by
    rw [hy, Pi.smul_apply, smul_eq_mul, ← hu, Units.inv_mul]
  apply ext_of_evaluations R b
  intro D
  rw [map_smul, smul_eq_mul, coordinateContraction_evaluation R _ _ _ hk,
    coordinateContraction_evaluation R _ _ _ hi]
  rw [differential_reframe R x y k u hu hy (D 0),
    differential_reframe R x y k u hu hy (D 1),
    differential_reframe R x y k u hu hy (D 2), hy]
  exact volume_chart_transition x v _ _ _ k u a

#print axioms coordinateContraction_evaluation
#print axioms coordinateContraction_smul
#print axioms coordinateContraction_eq_columns
#print axioms coordinateContraction_radial
#print axioms ext_of_evaluations
#print axioms coordinateContraction_transition

end

end Mumford.ProjectiveExteriorContraction
