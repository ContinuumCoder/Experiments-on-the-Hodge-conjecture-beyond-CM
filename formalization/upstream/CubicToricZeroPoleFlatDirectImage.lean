import Mumford.CubicToricZeroPoleDirectImage
import Mumford.CubicToricCoefficientLineBundle
import MumfordUpstream.AffineFlatLineBundleSections

/-! The degree-zero direct-image calculation holds on affine flat Newton charts. -/

namespace MumfordUpstream.CubicToricZeroPoleFlatDirectImage

open AlgebraicGeometry CategoryTheory Opposite
open Mumford.Cubic.Toric
open MumfordUpstream.AffineFlatLineBundleSections
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.Affine.TargetQuasicoherentImage
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5100000

private def originalGlobalSectionEquiv (k : Fin 6) :
    Γ(ambientNewtonSpace, ⊤) ≃ₗ[Γ(ambientNewtonSpace, ⊤)]
      (Coefficient.ModulePresheaf.coefficientModulePresheaf witnessNewtonToAmbient.appTop.hom
        (zeroPoleCoefficient k)).obj (op ⊤) := by
  let e : Γ(ambientNewtonSpace, ⊤) ≃+* NewtonAmbientRing :=
    (Scheme.ΓSpecIso (CommRingCat.of NewtonAmbientRing)).commRingCatIsoToRingEquiv
  let E := zeroPoleSectionOfPolynomialLinearEquiv k
  refine { __ := e.toAddEquiv.trans E.toAddEquiv, map_smul' := ?_ }
  intro r s
  change E (e (r * s)) =
    witnessNewtonScheme.presheaf.map (𝟙 (op ⊤)) (witnessNewtonToAmbient.appTop r) • E (e s)
  have hid := ConcreteCategory.congr_hom (witnessNewtonScheme.presheaf.map_id (op ⊤))
    (witnessNewtonToAmbient.appTop r)
  have hr : newtonBaseSectionRingMap ⊤ (e r) = witnessNewtonToAmbient.appTop r := by
    have ht : witnessNewtonToAmbient.appLE ⊤ ⊤ le_top = witnessNewtonToAmbient.appTop :=
      witnessNewtonToAmbient.appLE_eq_app
    change witnessNewtonToAmbient.appLE ⊤ ⊤ le_top (e.symm (e r)) = witnessNewtonToAmbient.appTop r
    exact (ConcreteCategory.congr_hom ht _).trans
      (congrArg witnessNewtonToAmbient.appTop (e.symm_apply_apply r))
  calc
    _ = E (e r • e s) := congrArg E (map_mul e r s)
    _ = e r • E (e s) := E.map_smul (e r) (e s)
    _ = _ := congrArg (fun z : Γ(witnessNewtonScheme, ⊤) => z • E (e s)) (hr.trans hid.symm)

private def pushedGlobalSectionEquiv
    {B : Type} [CommRing B] {P : Scheme} (b : P ⟶ Spec (CommRingCat.of B)) (L : P.Modules) :
    (Coefficient.ModulePresheaf.coefficientModulePresheaf
      (Spec.CoefficientCechComparison.specPullbackCoefficientMap (b := b)) L).obj (op ⊤) ≃ₗ[B]
    (moduleSpecΓFunctor.obj ((Scheme.Modules.pushforward b).obj L)) := by
  let F := Coefficient.ModulePresheaf.coefficientModulePresheaf
    (Spec.CoefficientCechComparison.specPullbackCoefficientMap (b := b)) L
  let h : b ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of B)).Opens) = ⊤ := by simp
  let E := (F.mapIso (eqToIso (congrArg op h))).symm.toLinearEquiv
  let e : F.obj (op (b ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of B)).Opens))) ≃ₗ[B]
      (moduleSpecΓFunctor.obj ((Scheme.Modules.pushforward b).obj L)) := by
    refine { __ := AddEquiv.refl _, map_smul' := ?_ }
    intro r x
    change Γ(L, b ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of B)).Opens)) at x
    exact congrArg (fun s : Γ(P, b ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of B)).Opens)) => s • x)
      (Global.ScalarBaseChange.globalFunction_pullback_restrict b
        ((Scheme.ΓSpecIso (CommRingCat.of B)).inv r) ⊤)
  exact E.trans e

/-- For each degree-four or degree-five zero-pole coefficient, the direct
image along an actual flat affine pullback of the Newton modification is free of rank one. -/
def zeroPoleCoefficientFlatDirectImageIso
    {B : Type} [CommRing B] {P : Scheme}
    {a : P ⟶ witnessNewtonScheme} {b : P ⟶ Spec (CommRingCat.of B)}
    {g : Spec (CommRingCat.of B) ⟶ ambientNewtonSpace} [Flat g]
    (H : IsPullback a b witnessNewtonToAmbient g) (k : Fin 6) :
    (tilde.functor (CommRingCat.of B)).obj (ModuleCat.of B B) ≅
      (Scheme.Modules.pushforward b).obj ((Scheme.Modules.pullback a).obj (zeroPoleCoefficient k)) := by
  letI : IsAffine ambientNewtonSpace := inferInstanceAs (IsAffine (Spec (CommRingCat.of NewtonAmbientRing)))
  let L := coefficientLineBundle (zeroPoleHeight k)
  let N := (Scheme.Modules.pushforward b).obj (L.pullback a).sheaf
  letI : IsProper b := MorphismProperty.of_isPullback (P := @IsProper) H inferInstance
  letI : Algebra Γ(ambientNewtonSpace, ⊤) B :=
    (Spec.CoefficientCechComparison.specBaseCoefficientMap g).toAlgebra
  let e := specFlatLineBundleGlobalSectionsEquiv H L
    witnessNewtonMaximalOpens witnessNewtonMaximalOpens_cover
    (fun i => isAffineOpen_opensRange (witnessNewtonFaceOpen (maximalFace i)))
    (fun i => ⟨coefficientFaceFrame (zeroPoleHeight k) (maximalFace i)⟩)
  let E : B ≃ₗ[B] moduleSpecΓFunctor.obj N :=
    (TensorProduct.AlgebraTensorModule.rid Γ(ambientNewtonSpace, ⊤) B B).symm.trans
      ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B) (originalGlobalSectionEquiv k)).trans
        (e.trans (pushedGlobalSectionEquiv b (L.pullback a).sheaf)))
  letI : N.IsQuasicoherent := quasiCompact_separated_directImage_over_spectrum b (L.pullback a).sheaf
  let eN : (tilde.functor (CommRingCat.of B)).obj (moduleSpecΓFunctor.obj N) ≅ N :=
    asIso N.fromTildeΓ
  exact (tilde.functor _).mapIso E.toModuleIso ≪≫ eN

#print axioms zeroPoleCoefficientFlatDirectImageIso

end
end MumfordUpstream.CubicToricZeroPoleFlatDirectImage
