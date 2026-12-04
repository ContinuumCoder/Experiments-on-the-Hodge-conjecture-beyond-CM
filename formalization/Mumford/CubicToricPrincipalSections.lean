import Mumford.CubicToricRayHeightSections
import Mumford.CubicToricAmpleIdeal
import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! On each affine face, the genuine coefficient sheaf restricts
along any principal open of the original base by module localization. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false

abbrev facePrincipalOpen (S : NewtonFace) (r : NewtonAmbientRing) :
    (Spec (CommRingCat.of (NewtonFaceRing S))).Opens :=
  PrimeSpectrum.basicOpen (ambientRingToFace S r)

theorem facePrincipalOpen_preimage (S : NewtonFace) (r : NewtonAmbientRing) :
    (witnessNewtonFaceOpen S) ⁻¹ᵁ (witnessNewtonToAmbient ⁻¹ᵁ (PrimeSpectrum.basicOpen r)) =
      facePrincipalOpen S r := by
  ext x
  change witnessNewtonToAmbient (witnessNewtonFaceOpen S x) ∈ PrimeSpectrum.basicOpen r ↔ _
  rw [← Scheme.Hom.comp_apply,witnessNewtonToAmbient_chart]
  rfl

abbrev witnessFaceCoefficientModule (k : RayHeight.RayHeight) (S : NewtonFace) :
    (Spec (CommRingCat.of (NewtonFaceRing S))).Modules :=
  (RayHeight.witnessToricCoefficientModule k).restrict (witnessNewtonFaceOpen S)

abbrev witnessFaceCoefficientSectionPresheaf (k : RayHeight.RayHeight) (S : NewtonFace) :
    ((Spec (CommRingCat.of (NewtonFaceRing S))).Opens)ᵒᵖ ⥤ ModuleCat NewtonAmbientRing :=
  (modulesSpecToSheaf.obj (witnessFaceCoefficientModule k S)).obj ⋙
    ModuleCat.restrictScalars (ambientRingToFace S)

theorem witnessFaceCoefficient_principalLocalization (k : RayHeight.RayHeight) (S : NewtonFace)
    (r : NewtonAmbientRing) :
    IsLocalizedModule (Submonoid.powers r)
      ((witnessFaceCoefficientSectionPresheaf k S).map (facePrincipalOpen S r).leTop.op).hom := by
  let A := NewtonFaceRing S
  let N := witnessFaceCoefficientModule k S
  let F := (modulesSpecToSheaf.obj N).obj
  have hLocal : IsLocalizing (modulesSpecToSheaf.obj N) :=
    (isIso_fromTildeΓ_iff_isLocalizing N).mp inferInstance
  let T := F.obj (op ⊤)
  let U := F.obj (op (facePrincipalOpen S r))
  let g : T →ₗ[A] U := (F.map (facePrincipalOpen S r).leTop.op).hom
  letI : Algebra NewtonAmbientRing A := (ambientRingToFace S).toAlgebra
  letI : Module NewtonAmbientRing T := Module.compHom T (ambientRingToFace S)
  letI : Module NewtonAmbientRing U := Module.compHom U (ambientRingToFace S)
  letI : IsScalarTower NewtonAmbientRing A T := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower NewtonAmbientRing A U := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have hG : IsLocalizedModule (Submonoid.powers (ambientRingToFace S r)) g :=
    hLocal (ambientRingToFace S r)
  change IsLocalizedModule (Submonoid.powers r) (g.restrictScalars NewtonAmbientRing)
  exact IsLocalizedModule.restrictScalars_powers r g (h := hG)

#print axioms facePrincipalOpen_preimage
#print axioms witnessFaceCoefficient_principalLocalization

end
end Mumford.Cubic.Toric
