import MumfordUpstream.NativeProperMarkedLineProducts
import MumfordUpstream.PolynomialLineCharacter

/-! The scalar character of the parameter line and its literal point
fibre use the same coordinate as the marked product theorem. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Mumford.FiberBettiStalk
open MumfordUpstream.RelativeBoundaryCoordinates MumfordUpstream.GaussianWeierstrassGraphComparison
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable (d : Polynomial ℂ)
private abbrev B := affineSchemeOver ℂ (Localization.Away d)

def principalLineScalarPoint (s : principalLineWindow d) : schemeComplexPoints (B d) :=
  affineSchemePointHomeomorph _ (polynomialOpenEvalComplex d s.val s.property)

theorem principalLineScalarPoint_left (s : principalLineWindow d) :
    (principalLineScalarPoint d s).left =
      Spec.map (CommRingCat.ofHom (polynomialOpenEvalComplex d s.val s.property).toRingHom) :=
  affineComplexPointsOverEquiv_left _ _

theorem principalLineScalarPoint_coordinate (s : principalLineWindow d) :
    gaussianPrincipalParameterHomeomorph d (principalLineScalarPoint d s) = s := by
  apply Subtype.ext
  change ((affineSchemePointHomeomorph (Localization.Away d)).symm (principalLineScalarPoint d s))
      (algebraMap (Polynomial ℂ) (Localization.Away d) Polynomial.X) = s.val
  rw [principalLineScalarPoint,Homeomorph.symm_apply_apply]
  change polynomialOpenEval d s.val s.property (algebraMap (Polynomial ℂ) (Localization.Away d) Polynomial.X) = _
  rw [polynomialOpenEval_algebraMap,Polynomial.eval_X]

theorem exists_principalLineScalarPoint_eq (p : schemeComplexPoints (B d)) :
    ∃ s : principalLineWindow d, p = principalLineScalarPoint d s := by
  refine ⟨gaussianPrincipalParameterHomeomorph d p,?_⟩
  apply (gaussianPrincipalParameterHomeomorph d).injective
  rw [principalLineScalarPoint_coordinate]

variable {W : Over complexBase} (f : W ⟶ B d) (s : principalLineWindow d)

def principalLineScalarFibreHomeomorph :
    {x : schemeComplexPoints W // schemeComplexPointsFunctor.map f x = principalLineScalarPoint d s} ≃ₜ
      fiberSpace (principalLinePointMap d f) s.val :=
  Homeomorph.setCongr
    (s := {x : schemeComplexPoints W | schemeComplexPointsFunctor.map f x = principalLineScalarPoint d s})
    (t := {x : schemeComplexPoints W | principalLinePointMap d f x = s.val}) (by
    ext x
    change schemeComplexPointsFunctor.map f x = principalLineScalarPoint d s ↔
      principalLinePointMap d f x = s.val
    constructor
    · intro h
      change (gaussianPrincipalParameterHomeomorph d (schemeComplexPointsFunctor.map f x)).val = s.val
      rw [h,principalLineScalarPoint_coordinate]
    · intro h
      apply (gaussianPrincipalParameterHomeomorph d).injective
      rw [principalLineScalarPoint_coordinate]
      exact Subtype.ext h)

theorem principalLineScalarFibreHomeomorph_val
    (x : {x : schemeComplexPoints W // schemeComplexPointsFunctor.map f x = principalLineScalarPoint d s}) :
    (principalLineScalarFibreHomeomorph d f s x).val = x.val := rfl

#print axioms principalLineScalarPoint_coordinate
#print axioms principalLineScalarFibreHomeomorph_val

end
end MumfordUpstream.CubicAmbientTopology
