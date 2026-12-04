import Mumford.CubicNativeNewtonCommonRestriction

/-! The actual common-torus realizations retain the structure-sheaf
module action on each face. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry KaehlerDifferential
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme.IdealModule.BundleCycles

noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

def faceScalarToCommonTorus (S : NewtonFace) : Γ(witnessNewtonScheme, openFace S) →+* LaurentRing :=
  (rayRingToLaurent S).comp (faceSectionRingIso S).hom.hom

private theorem faceCoefficientLaurent_smul (k : RayHeight.RayHeight) (S : NewtonFace)
    (r : Γ(witnessNewtonScheme, openFace S))
    (x : Γ(RayHeight.witnessToricCoefficientModule k, openFace S)) :
    AddMonoidAlgebra.ofCoeff (RayHeight.toricCoefficientSectionExpansion k S (r • x)) =
      faceScalarToCommonTorus S r * AddMonoidAlgebra.ofCoeff (RayHeight.toricCoefficientSectionExpansion k S x) := by
  let h := schemeIdealModuleSectionLinear (RayHeight.witnessCoefficientImmersion k) (openFace S)
  let p := faceScalarToCommonTorus S
  change p (h (r • x)) = p r * p (h x)
  rw [map_smul,smul_eq_mul,map_mul]

theorem faceFourLaurent_smul (S : NewtonFace)
    (r : Γ(witnessNewtonScheme, openFace S)) (x : faceFourCoefficientSections S) (k : Fin 5) :
    faceFourLaurent S (fun j => r • x j) k = faceScalarToCommonTorus S r * faceFourLaurent S x k :=
  faceCoefficientLaurent_smul (zeroPoleHeight (fourHeightIndex k)) S r (x k)

theorem faceTopLaurent_smul (S : NewtonFace)
    (r : Γ(witnessNewtonScheme, openFace S)) (x : faceTopCoefficientSections S) :
    faceTopLaurent S (r • x) = faceScalarToCommonTorus S r * faceTopLaurent S x :=
  faceCoefficientLaurent_smul (zeroPoleHeight 5) S r x

theorem faceFourCoefficientToCommonForm_smul (S : NewtonFace)
    (r : Γ(witnessNewtonScheme, openFace S)) (x : faceFourCoefficientSections S) :
    faceFourCoefficientToCommonForm S (fun k => r • x k) =
      faceScalarToCommonTorus S r • faceFourCoefficientToCommonForm S x := by
  simp only [faceFourCoefficientToCommonForm,intrinsicLaurentFour,faceFourLaurent,
    faceCoefficientLaurent_smul,Finset.smul_sum,mul_assoc,mul_smul]

theorem faceTopCoefficientToCommonForm_smul (S : NewtonFace)
    (r : Γ(witnessNewtonScheme, openFace S)) (x : faceTopCoefficientSections S) :
    faceTopCoefficientToCommonForm S (r • x) =
      faceScalarToCommonTorus S r • faceTopCoefficientToCommonForm S x := by
  simp only [faceTopCoefficientToCommonForm,intrinsicLaurentTop,faceTopLaurent,
    faceCoefficientLaurent_smul,mul_smul]

#print axioms faceFourCoefficientToCommonForm_smul
#print axioms faceTopCoefficientToCommonForm_smul

end
end Mumford.Cubic.Toric
