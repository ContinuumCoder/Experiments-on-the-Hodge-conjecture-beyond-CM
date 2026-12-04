import MumfordUpstream.CubicAlgebraicAmbient
import MumfordUpstream.CubicProjectiveCoefficientBaseChange
import OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
import OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

/-! The native affine-base ambient chart is the product of the affine
parameter line and the standard projective four-space. -/

namespace MumfordUpstream.CubicAlgebraicAmbient

open AlgebraicGeometry CategoryTheory Limits
open CubicProjectiveBaseTransition
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000

abbrev ambientAffineLine := affineSchemeOver ℂ chartBase
abbrev ambientProjectiveFibre := Over.mk (projectiveSpaceToBase 4)

private theorem projectiveStructure_complex :
    projectiveStructure ℂ = projectiveSpaceToBase 4 := by
  rfl

def affineBaseModelOver : Over (Spec (.of ℂ)) :=
  Over.mk (projectiveStructure chartBase ≫ ambientAffineLine.hom)

private theorem affineBaseModel_isPullback :
    IsPullback (coefficientProjectiveMap (algebraMap ℂ chartBase)) (projectiveStructure chartBase)
      ambientProjectiveFibre.hom ambientAffineLine.hom := by
  change IsPullback (coefficientProjectiveMap (algebraMap ℂ chartBase)) (projectiveStructure chartBase)
    (projectiveSpaceToBase 4) (Spec.map (CommRingCat.ofHom (algebraMap ℂ chartBase)))
  rw [← projectiveStructure_complex]
  exact coefficientProjectiveMap_isPullback ℂ chartBase

/-- The product identified here is the actual standard projective
scheme times the affine parameter scheme, over the complex base. -/
def affineBaseModelProductIso : affineBaseModelOver ≅ ambientProjectiveFibre ⨯ ambientAffineLine := by
  let P := ambientProjectiveFibre
  let A := ambientAffineLine
  let h := affineBaseModel_isPullback
  let e := h.isoPullback
  let j := Over.prodLeftIsoPullback P A
  refine Over.isoMk (e ≪≫ j.symm) ?_
  rw [← (prod.snd (X := P) (Y := A)).w]
  change (e.hom ≫ j.inv) ≫ (prod.snd (X := P) (Y := A)).left ≫ A.hom =
    projectiveStructure chartBase ≫ A.hom
  rw [Category.assoc, Over.prodLeftIsoPullback_inv_snd_assoc]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ A.hom) h.isoPullback_hom_snd)

theorem affineBaseModelProductIso_fst :
    (affineBaseModelProductIso.hom ≫ prod.fst).left = coefficientProjectiveMap (algebraMap ℂ chartBase) := by
  change (affineBaseModel_isPullback.isoPullback.hom ≫
    (Over.prodLeftIsoPullback ambientProjectiveFibre ambientAffineLine).inv) ≫
      (prod.fst (X := ambientProjectiveFibre) (Y := ambientAffineLine)).left = _
  rw [Category.assoc, Over.prodLeftIsoPullback_inv_fst, affineBaseModel_isPullback.isoPullback_hom_fst]

theorem affineBaseModelProductIso_snd :
    (affineBaseModelProductIso.hom ≫ prod.snd).left = projectiveStructure chartBase := by
  change (affineBaseModel_isPullback.isoPullback.hom ≫
    (Over.prodLeftIsoPullback ambientProjectiveFibre ambientAffineLine).inv) ≫
      (prod.snd (X := ambientProjectiveFibre) (Y := ambientAffineLine)).left = _
  rw [Category.assoc, Over.prodLeftIsoPullback_inv_snd, affineBaseModel_isPullback.isoPullback_hom_snd]

#print axioms affineBaseModelProductIso
#print axioms affineBaseModelProductIso_fst
#print axioms affineBaseModelProductIso_snd

end

end MumfordUpstream.CubicAlgebraicAmbient
