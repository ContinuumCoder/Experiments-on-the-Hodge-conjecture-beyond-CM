import MumfordUpstream.CubicProjectiveSimplePoleRelation
import MumfordUpstream.CubicProjectiveTwistFrameEvaluation
import OAI.AlgebraicGeometry.SheafCohomology.Projective.GlobalTensorSectionCoherence

/-! # Tensoring with the actual standard coordinate section -/

namespace MumfordUpstream.CubicRelativeCoordinateFrames

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open CubicProjectiveAbsoluteCharts CubicProjectiveSimplePoleRelation CubicRelativeEuler CubicRelativeTwistFrames
open CubicProjectiveTwistFrames CubicProjectiveTwistFrameEvaluation CubicProjectiveOpenTensorSections
open CubicProjectiveFreeSections CubicProjectiveSimplePoleOverlaps
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.Quotients.FiniteDescent.ProjectiveCoordinatesApp.Construction
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open CoordinateExtensions.MvPolynomial

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
local instance (X : Scheme.{0}) : MonoidalCategory X.Modules := Monoidal.Scheme.Modules.monoidalCategory X

variable (R : Type) [CommRing R]

set_option maxHeartbeats 170000
set_option maxRecDepth 450
set_option maxSynthPendingDepth 5

private abbrev P := (positiveBundle R).sheaf

def coordinateFrameSection (i : Fin 5) : Γ(P R, homogeneousChart R i) :=
  FrameSections.overTrivializationSection (P R) (homogeneousChart R i) (ProjectiveCoordinates.frame (R := R) i 0) 1

def coordinateFrameIso (i : Fin 5) :
    (P R).restrict (homogeneousChart R i).ι ≅ Invertible.Scheme.Modules.unitObj (homogeneousChart R i).toScheme :=
  FrameSections.restrictTrivializationOfOverIso (P R) (homogeneousChart R i) (ProjectiveCoordinates.frame (R := R) i 0)

theorem coordinateFrameSection_app (i : Fin 5) :
    (coordinateSection R i).val.app (op (homogeneousChart R i)) (1 : Γ(relativeProjectiveFour R, homogeneousChart R i)) =
      coordinateFrameSection R i :=
  (ProjectiveCoordinates.sectionHom_app (R := R) i 0 i).trans
    (congrArg (FrameSections.overTrivializationSection (P R) (homogeneousChart R i)
      (ProjectiveCoordinates.frame (R := R) i 0)) (coordinateHyperplaneLocalEquation_self (R := R) i))

set_option backward.isDefEq.respectTransparency false in
theorem coordinateFrameSection_top (i : Fin 5) :
    (coordinateFrameIso R i).hom.val.app (op (⊤ : (homogeneousChart R i).toScheme.Opens))
      ((P R).presheaf.map (eqToHom (homogeneousChart R i).ι_image_top).op (coordinateFrameSection R i)) =
        (1 : Γ((homogeneousChart R i).toScheme, ⊤)) := by
  let U := homogeneousChart R i
  let E := coordinateFrameIso R i
  have h := OpenFrames.overTrivializationOfRestrictTrivializationOfOverIso (P R) U (ProjectiveCoordinates.frame (R := R) i 0)
  have hs : coordinateFrameSection R i = unitFrameSection (P R) U E :=
    congrArg (fun e => FrameSections.overTrivializationSection (P R) U e 1) h.symm
  exact (congrArg (fun z : Γ(P R, U) =>
    E.hom.val.app (op (⊤ : U.toScheme.Opens))
      ((P R).presheaf.map (eqToHom U.ι_image_top).op z)) hs).trans (nativeFrame_top (P R) U E)

set_option backward.isDefEq.respectTransparency false in
private theorem restrictStructureSection {X : Scheme.{0}} (P : X.Modules)
    (g : Line.Bundles.structureModule X ⟶ P) {U W : X.Opens} (h : W ≤ U) :
    P.presheaf.map (homOfLE h).op (g.app U (1 : Γ(X, U))) = g.app W (1 : Γ(X, W)) := by
  let f := (homOfLE h).op
  have hn := PresheafOfModules.naturality_apply g.val f (1 : Γ(X, U))
  exact hn.symm.trans (congrArg (g.val.app (op W)) (map_one (X.presheaf.map f).hom))

set_option backward.isDefEq.respectTransparency false in
private theorem coordinateSection_localEquation (i j : Fin 5) :
    (coordinateSection R j).app (homogeneousChart R i) (1 : Γ(relativeProjectiveFour R, homogeneousChart R i)) =
      (show Γ(relativeProjectiveFour R, homogeneousChart R i) from coordinateHyperplaneLocalEquation (R := R) i j) •
        (show Γ(P R, homogeneousChart R i) from coordinateFrameSection R i) := by
  let U := homogeneousChart R i
  let e := ProjectiveCoordinates.frame (R := R) i (0 : Fin 5)
  let r : Γ(relativeProjectiveFour R, U) := coordinateHyperplaneLocalEquation (R := R) i j
  let p := FrameSections.overTrivializationSection (P R) U e
  have h : r • p 1 = p r :=
    (FrameSections.overTrivializationSection_smul (P R) U e r 1).trans (congrArg p (mul_one r))
  exact (ProjectiveCoordinates.sectionHom_app (R := R) i 0 j).trans h.symm

set_option backward.isDefEq.respectTransparency false in
private theorem sectionFrame_transition {X : Scheme.{0}} (P : X.Modules) {U V W : X.Opens}
    (hi : W ≤ U) (hk : W ≤ V) (g : Line.Bundles.structureModule X ⟶ P)
    (a : Γ(X, U)) (p : Γ(P, U)) (q : Γ(P, V))
    (hI : g.app U (1 : Γ(X, U)) = a • p)
    (hK : g.app V (1 : Γ(X, V)) = q) :
    P.presheaf.map (homOfLE hk).op q =
      (show Γ(X, W) from X.presheaf.map (homOfLE hi).op a) •
        (show Γ(P, W) from P.presheaf.map (homOfLE hi).op p) := by
  let f := (homOfLE hi).op
  let h := (homOfLE hk).op
  calc
    _ = P.presheaf.map h (g.app V (1 : Γ(X, V))) := congrArg (P.presheaf.map h) hK.symm
    _ = g.app W (1 : Γ(X, W)) := restrictStructureSection P g hk
    _ = P.presheaf.map f (g.app U (1 : Γ(X, U))) := (restrictStructureSection P g hi).symm
    _ = P.presheaf.map f (a • p) := congrArg (P.presheaf.map f) hI
    _ = _ := P.map_smul (homOfLE hi) a p

set_option backward.isDefEq.respectTransparency false in
theorem coordinateFrameSection_transition (i k : Fin 5) :
    (P R).presheaf.map (homOfLE (coordinateOpenOverlap_le_right (R := R) i k)).op (coordinateFrameSection R k) =
      (coordinateOpenTransitionUnit (R := R) i k).val •
      (show Γ(P R, relativeOverlap R i k) from
        (P R).presheaf.map (homOfLE (coordinateOpenOverlap_le_left (R := R) i k)).op (coordinateFrameSection R i)) := by
  exact sectionFrame_transition (P R)
    (coordinateOpenOverlap_le_left (R := R) i k) (coordinateOpenOverlap_le_right (R := R) i k)
    (coordinateSection R k) (coordinateHyperplaneLocalEquation (R := R) i k)
    (coordinateFrameSection R i) (coordinateFrameSection R k)
    (coordinateSection_localEquation R i k) (coordinateFrameSection_app R k)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem tensorLeftAtTop_bijective {X Y : Scheme.{0}} (f : Y ⟶ X) [IsOpenImmersion f]
    (P Q : X.Modules) (e : P.restrict f ≅ Invertible.Scheme.Modules.unitObj Y)
    (y : Γ(P, f ''ᵁ (⊤ : Y.Opens)))
    (hy : e.hom.val.app (op (⊤ : Y.Opens)) y = (1 : Γ(Y, ⊤))) :
    Function.Bijective (fun x => TensorSections.tensorSection P Q (f ''ᵁ (⊤ : Y.Opens)) y x) := by
  let U : Y.Opens := ⊤
  let F := sectionEvaluation Y U
  let P' := P.restrict f
  let Q' := Q.restrict f
  let E := restrictTensorSectionIso f P Q
  let u := e ≪≫ (TensorSections.monoidalUnitObjIso Y).symm
  let J := E ≪≫ (u ⊗ᵢ Iso.refl Q') ≪≫ λ_ Q'
  have hu : u.hom.val.app (op U) y = TensorSections.monoidalUnitSection Y := by
    change (TensorSections.monoidalUnitObjIso Y).inv.val.app (op U) (e.hom.val.app (op U) y) = _
    exact congrArg ((TensorSections.monoidalUnitObjIso Y).inv.val.app (op U)) hy
  have h (x : Γ(Q, f ''ᵁ U)) : (F.mapIso J).hom (TensorSections.tensorSection P Q (f ''ᵁ U) y x) = x := by
    let p := TensorSections.tensorSection P Q (f ''ᵁ U) y x
    let q := TensorSections.tensorSection P' Q' U y x
    have hE : E.hom.val.app (op U) p = q :=
      (congrArg (E.hom.val.app (op U)) (restrictTensorSectionIso_inv_pure f P Q U y x).symm).trans
        (SectionIdentities.Scheme.Modules.iso_inv_hom_app_applyT E (op U) q)
    have hTensor : (u.hom ⊗ₘ 𝟙 Q').val.app (op U) q =
        TensorSections.tensorSection (𝟙_ Y.Modules) Q' U (TensorSections.monoidalUnitSection Y) x :=
      (TensorFrameSections.tensorSection_map (X := Y) u.hom (𝟙 Q') U y x).trans
        (congrArg₂ (TensorSections.tensorSection (𝟙_ Y.Modules) Q' U) hu rfl)
    let t := (λ_ Q').hom.val.app (op U)
    change t ((u.hom ⊗ₘ 𝟙 Q').val.app (op U) (E.hom.val.app (op U) p)) = x
    exact (congrArg (fun s => t ((u.hom ⊗ₘ 𝟙 Q').val.app (op U) s)) hE).trans
      ((congrArg t hTensor).trans (GlobalTensorSectionCoherence.leftUnitor_tensorSection_top Q' x))
  have heq : (fun x => TensorSections.tensorSection P Q (f ''ᵁ U) y x) = (F.mapIso J).inv := by
    funext x
    apply (ConcreteCategory.bijective_of_isIso (F.mapIso J).hom).1
    exact (h x).trans (ConcreteCategory.congr_hom (F.mapIso J).inv_hom_id x).symm
  rw [heq]
  exact ConcreteCategory.bijective_of_isIso (F.mapIso J).inv

set_option backward.isDefEq.respectTransparency false in
theorem tensorWithCoordinateFrame_bijective (Q : (relativeProjectiveFour R).Modules) (i : Fin 5) :
    Function.Bijective (fun x : Γ(Q, homogeneousChart R i) =>
      TensorSections.tensorSection (P R) Q (homogeneousChart R i) (coordinateFrameSection R i) x) := by
  let U := homogeneousChart R i
  let p := coordinateFrameSection R i
  have cast (W : (relativeProjectiveFour R).Opens) (h : W = U)
      (hb : Function.Bijective (fun (x : Γ(Q, W)) =>
        TensorSections.tensorSection (P R) Q W ((P R).presheaf.map (eqToHom h).op p) x)) :
      Function.Bijective (fun (x : Γ(Q, U)) => TensorSections.tensorSection (P R) Q U p x) := by
    subst W
    have ht : (P R).presheaf.map (𝟙 (op U)) p = p := ConcreteCategory.congr_hom ((P R).presheaf.map_id (op U)) p
    exact (congrArg (fun z : Γ(P R, U) =>
      Function.Bijective (fun (x : Γ(Q, U)) => TensorSections.tensorSection (P R) Q U z x)) ht).mp hb
  exact cast (U.ι ''ᵁ ⊤) U.ι_image_top
    (tensorLeftAtTop_bijective U.ι (P R) Q (coordinateFrameIso R i)
      ((P R).presheaf.map (eqToHom U.ι_image_top).op p) (coordinateFrameSection_top R i))

#print axioms coordinateFrameSection_transition
#print axioms tensorWithCoordinateFrame_bijective

end

end MumfordUpstream.CubicRelativeCoordinateFrames
