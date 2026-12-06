import MumfordUpstream.CubicNewtonMaximalLogNumerator
import MumfordUpstream.CubicWitnessNewtonBoundaryChart
import MumfordUpstream.AlgebraicExteriorModuleSheaf

/-! The actual section ring of an affine Newton face is étale over
the polynomial coordinates of any containing maximal chart. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private abbrev P := MvPolynomial (Fin 5) ℂ
private abbrev X := witnessNewtonScheme
private abbrev Z := Over.mk witnessNewtonToComplex
private abbrev R (S : NewtonFace) := ↥Γ(witnessNewtonScheme, openFace S)

local instance newtonFacePolynomialScalars (S : NewtonFace) :
    Algebra ℂ Γ(witnessNewtonScheme, openFace S) :=
  specSectionScalarAlgebra witnessNewtonToComplex (openFace S)

/-- Polynomial coordinates restricted to the genuine affine face. -/
def newtonFacePolynomialAlgHom (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) : P →ₐ[ℂ] R S :=
  (sectionRestriction Z (homOfLE (openFace_le ha)).op).comp
    (newtonPolynomialSectionRingAlgEquiv a).symm.toAlgHom

theorem newtonFacePolynomialAlgHom_exceptional (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :
    newtonFacePolynomialAlgHom S a ha (chartExceptionalEquation a) = newtonExceptionalSection S a ha := by
  change sectionRestriction Z (homOfLE (openFace_le ha)).op
    ((newtonPolynomialSectionRingAlgEquiv a).symm (chartExceptionalEquation a)) = _
  rw [newtonPolynomialSectionRingAlgEquiv_symm_exceptional]
  exact newtonExceptionalSection_restrict ha a le_rfl

theorem newtonFacePolynomialAlgHom_etale (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) :
    Etale (Spec.map (CommRingCat.ofHom (newtonFacePolynomialAlgHom S a ha).toRingHom)) := by
  let U := openFace (maximalFace a)
  let V := openFace S
  let hU : IsAffineOpen U := isAffineOpen_opensRange (witnessNewtonFaceOpen (maximalFace a))
  let hV : IsAffineOpen V := isAffineOpen_opensRange (witnessNewtonFaceOpen S)
  let f := (homOfLE (openFace_le ha)).op
  let r := X.presheaf.map f
  have hSpec : Spec.map r ≫ hU.fromSpec = hV.fromSpec := hU.map_fromSpec hV f
  let : IsOpenImmersion (Spec.map r ≫ hU.fromSpec) := by
    rw [hSpec]
    infer_instance
  let : IsOpenImmersion (Spec.map r) := IsOpenImmersion.of_comp _ hU.fromSpec
  let e := (newtonPolynomialSectionRingAlgEquiv a).symm.toRingEquiv.toCommRingCatIso
  change Etale (Spec.map (e.hom ≫ r))
  rw [Spec.map_comp]
  let : IsIso (Spec.map e.hom) := inferInstance
  infer_instance

#print axioms newtonFacePolynomialAlgHom_exceptional
#print axioms newtonFacePolynomialAlgHom_etale

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
