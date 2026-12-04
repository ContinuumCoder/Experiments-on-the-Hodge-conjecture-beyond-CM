import MumfordUpstream.CubicNewtonCartierIdealOnFaces
import MumfordUpstream.CartierLogAffineRestriction

/-! On the Newton modification the unit calculation for exceptional
monomials gives the actual Cartier logarithmic section transition. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Opposite
open Mumford.Cubic Mumford.Cubic.Toric
open MumfordUpstream.AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Exterior.Localization
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private abbrev X := witnessNewtonScheme
private abbrev I := newtonExceptionalIdeal
private abbrev Z := Over.mk (witnessNewtonToAmbient ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ NewtonAmbientRing)))
private abbrev R (S : NewtonFace) := ↥Γ(witnessNewtonScheme, openFace S)

local instance newtonFaceSectionComplex (S : NewtonFace) :
    Algebra ℂ Γ(witnessNewtonScheme, openFace S) :=
  specSectionScalarAlgebra Z.hom (openFace S)

private def faceAffine (S : NewtonFace) : X.affineOpens :=
  ⟨openFace S, isAffineOpen_opensRange (witnessNewtonFaceOpen S)⟩

private theorem newtonConormalIdeal_face_principal (S : NewtonFace) (a : Fin 29)
    (ha : S ≤ maximalFace a) :
    conormalIdeal Z I.subschemeι (op (openFace S)) = Ideal.span {newtonExceptionalSection S a ha} := by
  change RingHom.ker (I.subschemeι.app (faceAffine S).1).hom = Ideal.span {newtonExceptionalSection S a ha}
  rw [← Scheme.Hom.ker_apply I.subschemeι (faceAffine S), Scheme.IdealSheafData.ker_subschemeι]
  exact newtonExceptionalIdeal_face_principal S a ha

/-- Native logarithmic numerators on each actual affine Newton face
give sections of the intrinsic Cartier log module. -/
def newtonExceptionalLogSection (q : ℕ) (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a)
    (w : logNumeratorLattice (K := ℂ) q (newtonExceptionalSection S a ha)) :
    (newtonExceptionalLogForms q).val.obj (op (openFace S)) :=
  cartierLogAffineSectionFromNumerator Z I.subschemeι q (faceAffine S) (newtonExceptionalSection S a ha)
    (newtonConormalIdeal_face_principal S a ha) (newtonExceptionalSection_isRegular S a ha)
    newtonExceptionalIdeal_isInvertible w

/-- Restriction of intrinsic log forms on the Newton cover is exactly
restriction of their native numerators and the explicit monomial unit. -/
theorem newtonExceptionalLogSection_restrict (q : ℕ) {S T : NewtonFace} (h : S ≤ T)
    (a b : Fin 29) (ha : T ≤ maximalFace a) (hb : S ≤ maximalFace b)
    (w : logNumeratorLattice (K := ℂ) q (newtonExceptionalSection T a ha))
    (v : logNumeratorLattice (K := ℂ) q (newtonExceptionalSection S b hb))
    (hn : let f := (homOfLE (openFace_le h)).op
      letI : Algebra (R T) (R S) := (sectionRestriction Z f).toRingHom.toAlgebra
      letI : IsScalarTower ℂ (R T) (R S) :=
        IsScalarTower.of_algebraMap_eq (fun x => ((sectionRestriction Z f).commutes x).symm)
      (logNumeratorRestriction (K := ℂ) (B := R S) q (newtonExceptionalSection T a ha) w).val =
        (newtonExceptionalSectionUnit S a b (h.trans ha) hb).val • v.val) :
    (newtonExceptionalLogForms q).val.map (homOfLE (openFace_le h)).op
      (newtonExceptionalLogSection q T a ha w) = newtonExceptionalLogSection q S b hb v := by
  let U := faceAffine T
  let V := faceAffine S
  let t := newtonExceptionalSection T a ha
  let s := newtonExceptionalSection S b hb
  let u := newtonExceptionalSectionUnit S a b (h.trans ha) hb
  have he : sectionRestriction Z (homOfLE (openFace_le h)).op t = u.val * s :=
    (newtonExceptionalSection_restrict h a ha).trans
      (newtonExceptionalSection_transition S a b (h.trans ha) hb)
  exact cartierLogAffineSectionFromNumerator_restrict Z I.subschemeι q U V (openFace_le h)
    t s u (newtonConormalIdeal_face_principal T a ha) (newtonExceptionalSection_isRegular T a ha)
    (newtonConormalIdeal_face_principal S b hb) (newtonExceptionalSection_isRegular S b hb)
    newtonExceptionalIdeal_isInvertible he w v hn

#print axioms newtonExceptionalLogSection
#print axioms newtonExceptionalLogSection_restrict

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
