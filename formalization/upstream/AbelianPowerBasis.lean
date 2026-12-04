import Mumford.PowerTensorCoordinates
import MumfordUpstream.AbelianH1Product
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # The split degree-one basis on every abelian power

A chosen basis of the scalar extension of `H¹(A)` gives the basis on
the actual product by the weight-one Künneth comparison and finite
product base change. The basis index retains the factor of the power.
-/

namespace Mumford.AbelianPowerHodge

noncomputable section

open Module Mumford.AbelianProducts Mumford.AbelianH1Product
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open scoped TensorProduct

private def uncurryCoordinates {ι α : Type*} {K : Type*} [Field K] :
    (ι → α → K) ≃ₗ[K] (ι × α → K) where
  toFun f ij := f ij.1 ij.2
  invFun f i j := f (i, j)
  left_inv := by intro f; rfl
  right_inv := by intro f; rfl
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

variable {K : Type*} [Field K] [Algebra ℚ K] {α : Type*} [Fintype α]

def powerH1Coordinates (A : AbelianVariety) (r : ℕ) (b : Basis α K (K ⊗[ℚ] A.variety.rationalCohomology 1)) :
    (K ⊗[ℚ] (finiteProduct r fun _ => A).variety.rationalCohomology 1) ≃ₗ[K] (Fin (r + 1) × α → K) :=
  (((finiteProductH1Equiv r (fun _ => A)).baseChange ℚ K _ _).trans
    (TensorProduct.piRight ℚ K K fun _ : Fin (r + 1) => A.variety.rationalCohomology 1)).trans
      ((LinearEquiv.piCongrRight fun _ : Fin (r + 1) => b.equivFun).trans uncurryCoordinates)

/-- The basis on the abelian power is determined by the basis on one factor. -/
def powerH1Basis (A : AbelianVariety) (r : ℕ) (b : Basis α K (K ⊗[ℚ] A.variety.rationalCohomology 1)) :
    Basis (Fin (r + 1) × α) K (K ⊗[ℚ] (finiteProduct r fun _ => A).variety.rationalCohomology 1) :=
  Basis.ofEquivFun (powerH1Coordinates A r b)

theorem powerH1Coordinates_tmul (A : AbelianVariety) (r : ℕ)
    (b : Basis α K (K ⊗[ℚ] A.variety.rationalCohomology 1)) (k : K)
    (v : (finiteProduct r fun _ => A).variety.rationalCohomology 1) (i : Fin (r + 1)) (a : α) :
    powerH1Coordinates A r b (k ⊗ₜ[ℚ] v) (i, a) =
      b.equivFun (k ⊗ₜ[ℚ] finiteProductH1Equiv r (fun _ => A) v i) a := by
  simp only [powerH1Coordinates, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    TensorProduct.piRight_apply, TensorProduct.piRightHom_tmul]
  rfl

end

#print axioms powerH1Coordinates_tmul

end Mumford.AbelianPowerHodge
