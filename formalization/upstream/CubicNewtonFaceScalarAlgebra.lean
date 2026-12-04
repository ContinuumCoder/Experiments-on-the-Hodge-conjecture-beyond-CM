import Mumford.CubicToricFaceSections
import Mumford.CubicToricBlowupProper
import OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport

/-! The canonical section-ring identification on each Newton face
respects the complex scalars from the actual structure morphism. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

/-- The complex structure morphism of the actual Newton scheme. -/
abbrev witnessNewtonToComplex :=
  witnessNewtonToAmbient ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ NewtonAmbientRing))

theorem witnessNewtonFace_structure (S : NewtonFace) :
    witnessNewtonFaceOpen S ≫ witnessNewtonToComplex =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (NewtonFaceRing S))) := by
  change witnessNewtonFaceOpen S ≫ witnessNewtonToAmbient ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ NewtonAmbientRing)) = _
  rw [← Category.assoc, witnessNewtonToAmbient_chart]
  change Spec.map (CommRingCat.ofHom (ambientRingToFace S)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ NewtonAmbientRing)) = _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  change ambientRingToFace S (C z) = algebraMap ℂ (NewtonFaceRing S) z
  change AddMonoidAlgebra.mapDomain (positiveCharacterInRays S)
    (AddMonoidAlgebra.single 0 z) = AddMonoidAlgebra.single 0 z
  rw [AddMonoidAlgebra.mapDomain_single, map_zero]

local instance newtonFaceActualScalars (S : NewtonFace) :
    Algebra ℂ Γ(witnessNewtonScheme, openFace S) :=
  specSectionScalarAlgebra witnessNewtonToComplex (openFace S)

/-- The literal face section-ring chart as a complex algebra
isomorphism, using the geometric scalar structure on the left. -/
def faceSectionAlgEquiv (S : NewtonFace) :
    Γ(witnessNewtonScheme, openFace S) ≃ₐ[ℂ] NewtonFaceRing S where
  toRingEquiv := (faceSectionRingIso S).commRingCatIsoToRingEquiv
  commutes' z := by
    let A := newtonFaceScheme.obj S
    let g := witnessNewtonFaceOpen S
    let e := (faceSectionRingIso S).hom
    let s := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
    change e (witnessNewtonToComplex.appLE ⊤ (openFace S) le_top (s z)) = _
    have he := faceSectionRingIso_hom S
    change e = g.appLE (openFace S) ⊤ _ ≫ _ at he
    have hComp : witnessNewtonToComplex.appLE ⊤ (openFace S) le_top ≫ e =
        (Spec.map (CommRingCat.ofHom (algebraMap ℂ (NewtonFaceRing S)))).appTop ≫
          (Scheme.ΓSpecIso (CommRingCat.of (NewtonFaceRing S))).hom := by
      rw [he, ← Category.assoc, Scheme.Hom.appLE_comp_appLE]
      have hTop : (g ≫ witnessNewtonToComplex).appLE ⊤ (⊤ : A.Opens) (by simp) =
        (g ≫ witnessNewtonToComplex).appTop := by
        rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
        congr
      rw [hTop, witnessNewtonFace_structure]
    have hs := ConcreteCategory.congr_hom hComp (s z)
    change e (witnessNewtonToComplex.appLE ⊤ (openFace S) le_top (s z)) = _ at hs
    refine hs.trans ?_
    have hNat := Scheme.ΓSpecIso_naturality
      (CommRingCat.ofHom (algebraMap ℂ (NewtonFaceRing S)))
    have hScalar : s ≫ (Spec.map (CommRingCat.ofHom (algebraMap ℂ (NewtonFaceRing S)))).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (NewtonFaceRing S))).hom =
      CommRingCat.ofHom (algebraMap ℂ (NewtonFaceRing S)) := by
      rw [hNat, Iso.inv_hom_id_assoc]
    exact ConcreteCategory.congr_hom hScalar z

#print axioms faceSectionAlgEquiv

end
end Mumford.Cubic.Toric
