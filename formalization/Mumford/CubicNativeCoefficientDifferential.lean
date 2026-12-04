import Mumford.CubicNativeLaurentDifferential
import Mumford.CubicNativeNewtonCommonRestriction
import Mumford.CubicToricZeroPoleDifferential

/-! The coefficient differential realizes the genuine exterior
differential on the common character torus. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry KaehlerDifferential

noncomputable section
set_option maxHeartbeats 6000000

def coefficientEuler (k : Fin 5) (g : LaurentRing) : LaurentRing :=
  AddMonoidAlgebra.ofCoeff (differentiateCoefficient k g.coeff)

theorem coefficientEuler_add (k : Fin 5) (g h : LaurentRing) :
    coefficientEuler k (g+h) = coefficientEuler k g + coefficientEuler k h := by
  simp [coefficientEuler]

private theorem coefficientEuler_smul (k : Fin 5) (c : ℂ) (g : LaurentRing) :
    coefficientEuler k (c • g) = c • coefficientEuler k g := by
  apply AddMonoidAlgebra.coeff_injective
  ext u
  simp only [coefficientEuler,AddMonoidAlgebra.coeff_ofCoeff,AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply,
    differentiateCoefficient_apply,smul_eq_mul]
  ring

private theorem coefficientEuler_single (k : Fin 5) (u : LatticeCharacter) (c : ℂ) :
    coefficientEuler k (AddMonoidAlgebra.single u c) =
      AddMonoidAlgebra.single u (exteriorCoefficient k u * c) := by
  apply AddMonoidAlgebra.coeff_injective
  ext v
  by_cases h : v = u
  · subst v
    simp [coefficientEuler,differentiateCoefficient_apply]
  · simp [coefficientEuler,differentiateCoefficient_apply,Finsupp.single_apply,h,Ne.symm h]

theorem coefficientEuler_mul (k : Fin 5) (P Z : LaurentRing) :
    coefficientEuler k (P * Z) = P * coefficientEuler k Z + coefficientEuler k P * Z := by
  induction P using AddMonoidAlgebra.induction_on with
  | of u =>
    induction Z using AddMonoidAlgebra.induction_on with
    | of v =>
      let U : LaurentRing := AddMonoidAlgebra.single u 1
      let V : LaurentRing := AddMonoidAlgebra.single v 1
      change coefficientEuler k (U * V) = U * coefficientEuler k V + coefficientEuler k U * V
      dsimp only [U,V]
      simp only [AddMonoidAlgebra.single_mul_single,coefficientEuler_single,mul_one,one_mul,
        ← AddMonoidAlgebra.single_add]
      congr 1
      simp only [exteriorCoefficient,Pi.add_apply,Int.cast_add]
      ring
    | add a b ha hb =>
      simp only [mul_add,coefficientEuler_add,ha,hb]
      abel
    | smul c a ha =>
      rw [mul_smul_comm,coefficientEuler_smul,ha,smul_add,coefficientEuler_smul,← mul_smul_comm,
        ← mul_smul_comm]
  | add a b ha hb =>
    simp only [add_mul,coefficientEuler_add,ha,hb]
    abel
  | smul c a ha =>
    rw [smul_mul_assoc,coefficientEuler_smul,ha,smul_add,coefficientEuler_smul,
      ← smul_mul_assoc,← smul_mul_assoc]

private theorem native_D_unsignedLaurentFourTerm (k : Fin 5) (g : LaurentRing) :
    nativeExteriorDerivative LaurentRing 4 (unsignedLaurentFourTerm k g) =
      intrinsicLaurentTop (coefficientEuler k g) := by
  induction g using AddMonoidAlgebra.induction_on with
  | of u =>
    change nativeExteriorDerivative LaurentRing 4 (unsignedLaurentFourTerm k (AddMonoidAlgebra.single u 1)) = _
    rw [native_D_unsignedLaurentFour_monomial]
    congr 1
    apply AddMonoidAlgebra.coeff_injective
    ext v
    by_cases hv : v = u
    · subst v
      simp [coefficientEuler,differentiateCoefficient_apply,signOfOmission]
      rfl
    · simp [coefficientEuler,differentiateCoefficient_apply,AddMonoidAlgebra.coeff_single,hv,Ne.symm hv]
  | add g h hG hH =>
    simp only [unsignedLaurentFourTerm,add_smul,map_add,coefficientEuler_add,intrinsicLaurentTop] at hG hH ⊢
    rw [hG,hH]
  | smul c g hG =>
    have hT : unsignedLaurentFourTerm k (c • g) = c • unsignedLaurentFourTerm k g :=
      smul_assoc c g _
    rw [coefficientEuler_smul,hT,map_smul,hG]
    exact (smul_assoc c (coefficientEuler k g) _).symm

def coefficientLaurentFour (g : Fin 5 → LaurentRing) : ⋀[LaurentRing]^4 Ω[LaurentRing⁄ℂ] :=
  ∑ k, unsignedLaurentFourTerm k (g k)

theorem coefficientLaurentFour_eq_signed (g : Fin 5 → LaurentRing) :
    coefficientLaurentFour g =
      intrinsicLaurentFour (fun k => algebraMap ℂ LaurentRing (signOfOmission k) * g k) := by
  unfold coefficientLaurentFour intrinsicLaurentFour unsignedLaurentFourTerm
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  rw [mul_right_comm, ← map_mul,signOfOmission_sq,map_one,one_mul]

theorem native_D_coefficientLaurentFour (g : Fin 5 → LaurentRing) :
    nativeExteriorDerivative LaurentRing 4 (coefficientLaurentFour g) =
      intrinsicLaurentTop (∑ k, coefficientEuler k (g k)) := by
  simp only [coefficientLaurentFour,map_sum,native_D_unsignedLaurentFourTerm,
    intrinsicLaurentTop,Finset.sum_smul]

theorem native_D_faceCoefficientFourForm (S : NewtonFace) (x : faceFourCoefficientSections S) :
    nativeExteriorDerivative LaurentRing 4 (coefficientLaurentFour (faceFourLaurent S x)) =
      faceTopCoefficientToCommonForm S (∑ k, differentiateCoefficientSection k S (x k)) := by
  rw [native_D_coefficientLaurentFour,faceTopCoefficientToCommonForm,faceTopLaurent]
  congr 1
  rw [map_sum]
  have h (k : Fin 5) : RayHeight.toricCoefficientSectionExpansion (zeroPoleHeight 5) S
      (differentiateCoefficientSection k S (x k)) =
      differentiateCoefficient k (faceFourLaurent S x k).coeff :=
    differentiateCoefficientSection_expansion k S (x k)
  apply AddMonoidAlgebra.coeff_injective
  simp only [AddMonoidAlgebra.coeff_sum,AddMonoidAlgebra.coeff_ofCoeff,coefficientEuler,h]

#print axioms native_D_faceCoefficientFourForm

end
end Mumford.Cubic.Toric
