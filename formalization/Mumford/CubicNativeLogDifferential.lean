import Mumford.CubicNativeExteriorDerivative
import Mumford.CubicLogNumeratorBaseChange

/-! The native exterior differential satisfies the two identities
needed to differentiate logarithmic numerators. -/

namespace Mumford.Cubic

open KaehlerDifferential
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable (A : Type) [CommRing A] [Algebra ℂ A]

private theorem logNumeratorMap_smul_scalar (q : ℕ) (t : A) (c : ℂ) (w : ⋀[A]^q Ω[A⁄ℂ]) :
    logNumeratorMap q t (c • w) = c • logNumeratorMap q t w :=
  map_smul ((logNumeratorMap (K := ℂ) q t).restrictScalars ℂ) c w

theorem nativeExterior_induction (q : ℕ) (P : (⋀[A]^q Ω[A⁄ℂ]) → Prop)
    (h0 : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ (c : ℂ) x, P x → P (c • x))
    (hg : ∀ (c : A) (v : Fin q → A), P (c • exteriorPower.ιMulti A q (fun j => D ℂ A (v j))))
    (w : ⋀[A]^q Ω[A⁄ℂ]) : P w := by
  let e := Exterior.Forms.exteriorFormsEquiv A q
  obtain ⟨x,hx⟩ := e.surjective w
  rw [← hx]
  clear hx w
  obtain ⟨r,rfl⟩ := (Algebraic.Forms.relations A q).mkQ_surjective x
  induction r using Finsupp.induction_linear with
  | zero => simpa only [map_zero] using h0
  | add x y hx hy => simpa only [map_add] using ha _ _ hx hy
  | single v c =>
    have he : e ((Algebraic.Forms.relations A q).mkQ (Algebraic.Forms.symbol A v)) =
        (v 0) • exteriorPower.ιMulti A q (fun j => D ℂ A (Fin.tail v j)) :=
      Exterior.Forms.exteriorFormsEquiv_symbol A q v
    have hc : Finsupp.single v c = c • Algebraic.Forms.symbol A v := by
      simp [Algebraic.Forms.symbol]
    rw [hc,map_smul,map_smul,he]
    exact hs _ _ (hg _ _)

theorem nativeExteriorDerivative_square (q : ℕ) (w : ⋀[A]^q Ω[A⁄ℂ]) :
    nativeExteriorDerivative A (q+1) (nativeExteriorDerivative A q w) = 0 := by
  simp only [nativeExteriorDerivative,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  have h := LinearMap.congr_fun (Algebraic.Forms.differential_squared A q)
    ((Exterior.Forms.exteriorFormsEquiv A q).symm w)
  simp only [LinearMap.comp_apply,LinearMap.zero_apply] at h
  rw [h]
  exact (Exterior.Forms.exteriorFormsEquiv A (q+1+1)).map_zero

theorem nativeExteriorDerivative_smul (q : ℕ) (t : A) (w : ⋀[A]^q Ω[A⁄ℂ]) :
    nativeExteriorDerivative A q (t • w) =
      logNumeratorMap q t w + t • nativeExteriorDerivative A q w := by
  induction w using nativeExterior_induction A q with
  | h0 => simp
  | ha w v hw hv =>
    rw [smul_add,map_add,hw,hv,map_add,map_add,smul_add,add_add_add_comm]
  | hs c w hw =>
    rw [smul_comm t c,map_smul,hw,smul_add,logNumeratorMap_smul_scalar,map_smul,smul_comm t c]
  | hg a v =>
    apply Subtype.ext
    simp only [Submodule.coe_add,Submodule.coe_smul]
    rw [smul_smul,nativeExteriorDerivative_symbol_val,nativeExteriorDerivative_symbol_val]
    change ExteriorAlgebra.ι A (D ℂ A (t*a)) * ExteriorAlgebra.ιMulti A q (fun j => D ℂ A (v j)) =
      ExteriorAlgebra.ι A (D ℂ A t) * (a • ExteriorAlgebra.ιMulti A q (fun j => D ℂ A (v j))) +
      t • (ExteriorAlgebra.ι A (D ℂ A a) * ExteriorAlgebra.ιMulti A q (fun j => D ℂ A (v j)))
    rw [Derivation.leibniz,map_add,map_smul,map_smul,add_mul,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,add_comm]

theorem nativeExteriorDerivative_logNumeratorMap (q : ℕ) (t : A) (w : ⋀[A]^q Ω[A⁄ℂ]) :
    nativeExteriorDerivative A (q+1) (logNumeratorMap q t w) =
      -logNumeratorMap (q+1) t (nativeExteriorDerivative A q w) := by
  induction w using nativeExterior_induction A q with
  | h0 => simp
  | ha w v hw hv =>
    rw [map_add,map_add,hw,hv,map_add,map_add]
    abel
  | hs c w hw =>
    rw [logNumeratorMap_smul_scalar,map_smul,hw,map_smul,logNumeratorMap_smul_scalar,smul_neg]
  | hg a v =>
    have h : logNumeratorMap q t (a • exteriorPower.ιMulti A q (fun j => D ℂ A (v j))) =
        a • exteriorPower.ιMulti A (q+1) (fun j => D ℂ A ((Fin.cons t v : Fin (q+1) → A) j)) := by
      rw [map_smul,logNumeratorMap_ιMulti]
      congr 2
      funext j
      exact Fin.cases rfl (fun _ => rfl) j
    apply Subtype.ext
    simp only [Submodule.coe_neg]
    rw [h,nativeExteriorDerivative_symbol_val,nativeExteriorDerivative_symbol]
    have hTail : (fun j => D ℂ A ((Fin.cons t v : Fin (q+1) → A) j)) ∘ Fin.succ =
        fun j => D ℂ A (v j) := by
      rfl
    rw [ExteriorAlgebra.ιMulti_succ_apply,Matrix.vecTail,hTail]
    change ExteriorAlgebra.ι A (D ℂ A a) *
        (ExteriorAlgebra.ι A (D ℂ A t) * ExteriorAlgebra.ιMulti A q (fun j => D ℂ A (v j))) =
      -(ExteriorAlgebra.ι A (D ℂ A t) *
        ExteriorAlgebra.ιMulti A (q+1) (Fin.cons (D ℂ A a) (fun j => D ℂ A (v j))))
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    change ExteriorAlgebra.ι A (D ℂ A a) *
        (ExteriorAlgebra.ι A (D ℂ A t) * ExteriorAlgebra.ιMulti A q (fun j => D ℂ A (v j))) =
      -(ExteriorAlgebra.ι A (D ℂ A t) *
        (ExteriorAlgebra.ι A (D ℂ A a) * ExteriorAlgebra.ιMulti A q (fun j => D ℂ A (v j))))
    rw [← mul_assoc,← mul_assoc,← neg_mul]
    exact congrArg (fun x => x * ExteriorAlgebra.ιMulti A q (fun j => D ℂ A (v j)))
      (eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := A) (D ℂ A a) (D ℂ A t)))

#print axioms nativeExteriorDerivative_square
#print axioms nativeExteriorDerivative_smul
#print axioms nativeExteriorDerivative_logNumeratorMap

end
end Mumford.Cubic
