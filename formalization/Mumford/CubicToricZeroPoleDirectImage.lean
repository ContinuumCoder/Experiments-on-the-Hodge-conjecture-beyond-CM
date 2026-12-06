import Mumford.CubicToricBaseSections
import Mumford.CubicToricGlobalCoefficientSections
import Mumford.CubicNativeNewtonCommonScalar
import Mumford.CubicToricBlowupProper
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.TargetQuasicoherentImage

/-! Each zero-pole coefficient has free direct image on the affine Newton base. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme.IdealModule.BundleCycles
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.TargetQuasicoherentImage

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

private theorem faceScalarToCommonTorus_base (S : NewtonFace) (r : NewtonAmbientRing) :
    faceScalarToCommonTorus S ((newtonBaseSectionRingMap (openFace S)) r) = ambientToLaurent r := by
  have h : newtonBaseSectionRingMap (openFace S) ≫ (faceSectionRingIso S).hom =
      CommRingCat.ofHom (ambientRingToFace S) := by
    rw [newtonBaseSectionRingMap, faceSectionRingIso_hom, Category.assoc,
      Scheme.Hom.appLE_comp_appLE_assoc, witnessNewtonToAmbient_chart]
    change (Scheme.ΓSpecIso _).inv ≫ (Spec.map (CommRingCat.ofHom (ambientRingToFace S))).appTop ≫
      (Scheme.ΓSpecIso _).hom = _
    rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  change rayRingToLaurent S (((newtonBaseSectionRingMap (openFace S)) ≫ (faceSectionRingIso S).hom) r) = _
  rw [h]
  exact DFunLike.congr_fun (ambientToLaurent_factor S) r

private theorem coefficientSectionExpansion_base_smul (h : RayHeight.RayHeight) (S : NewtonFace)
    (r : NewtonAmbientRing) (x : NewtonBaseSection h (openFace S)) :
    AddMonoidAlgebra.ofCoeff (RayHeight.toricCoefficientSectionExpansion h S (r • x)) =
      ambientToLaurent r * AddMonoidAlgebra.ofCoeff (RayHeight.toricCoefficientSectionExpansion h S x) := by
  let f := schemeIdealModuleSectionLinear (RayHeight.witnessCoefficientImmersion h) (openFace S)
  change faceScalarToCommonTorus S (f ((newtonBaseSectionRingMap (openFace S)) r • x)) =
    ambientToLaurent r * faceScalarToCommonTorus S (f x)
  rw [map_smul, smul_eq_mul, map_mul, faceScalarToCommonTorus_base]

/-- The polynomial descriptions of global zero-pole coefficients are
linear over the actual affine base of the modification. -/
def zeroPoleSectionOfPolynomialLinearEquiv (k : Fin 6) :
    NewtonAmbientRing ≃ₗ[NewtonAmbientRing] NewtonBaseSection (zeroPoleHeight k) ⊤ where
  __ := zeroPoleSectionOfPolynomialAddEquiv k
  map_smul' r p := by
    let E := zeroPoleSectionOfPolynomialAddEquiv k
    change E (r * p) = r • E p
    obtain ⟨s,_,hs⟩ := existsUnique_zeroPoleSectionOfPolynomial k (r * p)
    exact (hs _ (zeroPoleSectionOfPolynomialAddEquiv_expansion k (r * p))).trans (hs _ (fun a => by
      let i := newtonBaseSectionRestriction (zeroPoleHeight k) (le_top : openFace (maximalFace a) ≤ ⊤)
      let f := RayHeight.toricCoefficientSectionExpansion (zeroPoleHeight k) (maximalFace a)
      change f (i (r • E p)) = _
      rw [map_smul]
      have h : f (r • i (E p)) = (ambientToLaurent r * AddMonoidAlgebra.ofCoeff (f (i (E p)))).coeff :=
        congrArg AddMonoidAlgebra.coeff
        (coefficientSectionExpansion_base_smul (zeroPoleHeight k) (maximalFace a) r (i (E p)))
      rw [h]
      have he : f (i (E p)) = (ambientToLaurent (ambientCharacterMonomial (ordinaryCoefficientBound k) * p)).coeff :=
        zeroPoleSectionOfPolynomialAddEquiv_expansion k p a
      rw [he, AddMonoidAlgebra.ofCoeff_coeff, ← map_mul]
      exact congrArg (fun x => (ambientToLaurent x).coeff) (mul_left_comm _ _ _))).symm

/-- The actual underived pushforward of each zero-pole coefficient
sheaf is the rank-one free sheaf on the affine Newton base. -/
def zeroPoleCoefficientDirectImageIso (k : Fin 6) :
    (tilde.functor (CommRingCat.of NewtonAmbientRing)).obj (ModuleCat.of NewtonAmbientRing NewtonAmbientRing) ≅
      (Scheme.Modules.pushforward witnessNewtonToAmbient).obj (zeroPoleCoefficient k) := by
  let N := (Scheme.Modules.pushforward witnessNewtonToAmbient).obj (zeroPoleCoefficient k)
  let : N.IsQuasicoherent :=
    quasiCompact_separated_directImage_over_spectrum witnessNewtonToAmbient (zeroPoleCoefficient k)
  let h := show witnessNewtonToAmbient ⁻¹ᵁ (⊤ : ambientNewtonSpace.Opens) = ⊤ from by simp
  let e : NewtonBaseSection (zeroPoleHeight k) ⊤ ≃ₗ[NewtonAmbientRing]
      NewtonBaseSection (zeroPoleHeight k) (witnessNewtonToAmbient ⁻¹ᵁ (⊤ : ambientNewtonSpace.Opens)) :=
    h.symm ▸ LinearEquiv.refl _ _
  let t : NewtonBaseSection (zeroPoleHeight k) (witnessNewtonToAmbient ⁻¹ᵁ (⊤ : ambientNewtonSpace.Opens)) ≃ₗ[NewtonAmbientRing]
      (moduleSpecΓFunctor.obj N) := by
    refine { __ := AddEquiv.refl _, map_smul' := ?_ }
    intro r x
    change ((newtonBaseSectionRingMap (witnessNewtonToAmbient ⁻¹ᵁ (⊤ : ambientNewtonSpace.Opens))) r) • x =
      (witnessNewtonToAmbient.app ⊤ ((Scheme.ΓSpecIso _).inv r)) • x
    rw [newtonBaseSectionRingMap, Scheme.Hom.appLE_eq_app, CommRingCat.comp_apply]
    rfl
  let p : NewtonAmbientRing ≃ₗ[NewtonAmbientRing] (moduleSpecΓFunctor.obj N) :=
    (zeroPoleSectionOfPolynomialLinearEquiv k).trans (e.trans t)
  exact (tilde.functor _).mapIso p.toModuleIso ≪≫ asIso N.fromTildeΓ

#print axioms zeroPoleSectionOfPolynomialLinearEquiv
#print axioms zeroPoleCoefficientDirectImageIso

end
end Mumford.Cubic.Toric
