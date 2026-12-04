import OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Forms
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

/-! The exterior differential used by the pinned algebraic de Rham
complex, expressed in the native exterior powers of Kähler differentials. -/

namespace Mumford.Cubic

open CategoryTheory KaehlerDifferential
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham

noncomputable section
set_option maxHeartbeats 4500000

variable (A : Type) [CommRing A] [Algebra ℂ A]

def nativeExteriorDerivative (q : ℕ) : (⋀[A]^q Ω[A⁄ℂ]) →ₗ[ℂ] (⋀[A]^(q+1) Ω[A⁄ℂ]) :=
  (Exterior.Forms.exteriorFormsEquiv A (q+1)).toLinearMap.comp
    ((Algebraic.Forms.differential A q).comp (Exterior.Forms.exteriorFormsEquiv A q).symm.toLinearMap)

theorem nativeExteriorDerivative_symbol (q : ℕ) (c : A) (v : Fin q → A) :
    nativeExteriorDerivative A q (c • exteriorPower.ιMulti A q (fun i => D ℂ A (v i))) =
      exteriorPower.ιMulti A (q+1) (Fin.cons (D ℂ A c) (fun i => D ℂ A (v i))) := by
  let α := Algebraic.Forms.formSymbol A (Fin.cons c v)
  have hα : Exterior.Forms.exteriorFormsEquiv A q α =
      c • exteriorPower.ιMulti A q (fun i => D ℂ A (v i)) := by
    dsimp only [α]
    rw [Exterior.Forms.exteriorFormsEquiv_symbol]
    simp
  rw [← hα]
  change Exterior.Forms.exteriorFormsEquiv A (q+1)
    (Algebraic.Forms.differential A q ((Exterior.Forms.exteriorFormsEquiv A q).symm
      (Exterior.Forms.exteriorFormsEquiv A q α))) = _
  simp only [LinearEquiv.symm_apply_apply]
  dsimp only [α]
  rw [Algebraic.Forms.differential_symbol,Exterior.Forms.exteriorFormsEquiv_symbol]
  simp only [Fin.cons_zero,Fin.cons_succ,one_smul]
  congr 1
  funext i
  exact Fin.cases (by simp) (fun j => by simp) i

theorem nativeExteriorDerivative_symbol_val (q : ℕ) (c : A) (v : Fin q → A) :
    (nativeExteriorDerivative A q (c • exteriorPower.ιMulti A q (fun i => D ℂ A (v i)))).val =
      ExteriorAlgebra.ι A (D ℂ A c) * ExteriorAlgebra.ιMulti A q (fun i => D ℂ A (v i)) := by
  rw [nativeExteriorDerivative_symbol]
  change ExteriorAlgebra.ιMulti A (q+1) (Fin.cons (D ℂ A c) (fun i => D ℂ A (v i))) = _
  rw [ExteriorAlgebra.ιMulti_succ_apply]
  congr 2

theorem nativeExteriorDerivative_natural {B : Type} [CommRing B] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) (q : ℕ) (v : ⋀[A]^q Ω[A⁄ℂ]) :
    nativeExteriorDerivative B q
        (formsMap (CommAlgCat.ofHom f) q v) =
      formsMap (CommAlgCat.ofHom f) (q+1)
        (nativeExteriorDerivative A q v) := by
  let α := (Exterior.Forms.exteriorFormsEquiv A q).symm v
  have hv : Exterior.Forms.exteriorFormsEquiv A q α = v :=
    (Exterior.Forms.exteriorFormsEquiv A q).apply_symm_apply v
  rw [← hv, ← Exterior.Forms.exteriorFormsEquiv_naturality, nativeExteriorDerivative,nativeExteriorDerivative]
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rw [← Exterior.Forms.exteriorFormsEquiv_naturality]
  congr 1
  exact LinearMap.congr_fun (Algebraic.Forms.pullback_differential f q).symm α

#print axioms nativeExteriorDerivative_symbol_val
#print axioms nativeExteriorDerivative_natural

end
end Mumford.Cubic
