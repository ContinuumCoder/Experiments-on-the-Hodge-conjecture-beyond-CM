import Mumford.CubicNativeExteriorDerivative

/-! The pole differential is the native de Rham differential after
inverting the strict-transform equation. -/

namespace Mumford.Cubic

open KaehlerDifferential

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]

theorem native_D_unit_inv (u : Aˣ) :
    D ℂ A u⁻¹.val = -((u⁻¹.val)^2 • D ℂ A u.val) := by
  have h : u.val • D ℂ A u⁻¹.val + u⁻¹.val • D ℂ A u.val = 0 := by
    rw [← Derivation.leibniz,Units.mul_inv,Derivation.map_one_eq_zero]
  have hh := congrArg (fun v : Ω[A⁄ℂ] => u⁻¹.val • v) h
  simp only [smul_add,smul_zero,smul_smul,Units.inv_mul,one_smul, ← pow_two] at hh
  exact eq_neg_of_add_eq_zero_left hh.symm.symm

theorem native_D_simplePole (g : Aˣ) (r : A) :
    D ℂ A (r * g⁻¹.val) = (g⁻¹.val)^2 • (g.val • D ℂ A r - r • D ℂ A g.val) := by
  rw [Derivation.leibniz,native_D_unit_inv,smul_neg,smul_smul,smul_sub,smul_smul,smul_smul]
  have hg : g⁻¹.val ^ 2 * g.val = g⁻¹.val := by rw [pow_two,mul_assoc,Units.inv_mul,mul_one]
  rw [hg,sub_eq_add_neg,add_comm,mul_comm r]

theorem nativeExteriorDerivative_simplePole_symbol_val (q : ℕ) (g : Aˣ) (r : A) (v : Fin q → A) :
    (nativeExteriorDerivative A q
      ((r * g⁻¹.val) • exteriorPower.ιMulti A q (fun i => D ℂ A (v i)))).val =
      (g⁻¹.val)^2 • (ExteriorAlgebra.ι A (g.val • D ℂ A r - r • D ℂ A g.val) *
        ExteriorAlgebra.ιMulti A q (fun i => D ℂ A (v i))) := by
  rw [nativeExteriorDerivative_symbol_val,native_D_simplePole,map_smul,smul_mul_assoc]

/-- The quotient rule expressed only with derivatives of regular
forms. This formula is useful after changing to a common rational
coordinate frame. -/
theorem nativeExteriorDerivative_div_symbol (q : ℕ) (g : Aˣ) (r : A) (v : Fin q → A) :
    let η := r • exteriorPower.ιMulti A q (fun j => D ℂ A (v j))
    nativeExteriorDerivative A q (g⁻¹.val • η) =
      (g⁻¹.val)^2 • (2 • (g.val • nativeExteriorDerivative A q η) -
        nativeExteriorDerivative A q (g.val • η)) := by
  dsimp only
  rw [smul_smul,smul_smul,mul_comm g⁻¹.val r]
  rw [two_nsmul]
  apply Subtype.ext
  rw [nativeExteriorDerivative_simplePole_symbol_val]
  simp only [Submodule.coe_smul,Submodule.coe_sub,Submodule.coe_add,nativeExteriorDerivative_symbol_val]
  congr 1
  rw [Derivation.leibniz]
  simp only [map_add,map_sub,map_smul,smul_mul_assoc,add_mul,sub_mul]
  abel

#print axioms nativeExteriorDerivative_simplePole_symbol_val

end
end Mumford.Cubic
