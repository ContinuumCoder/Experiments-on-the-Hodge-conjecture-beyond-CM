import MumfordUpstream.CubicProjectiveTwistFrameEvaluation
import MumfordUpstream.CubicRelativeEuler

/-! # Standard twist sections relative to an affine base ring -/

namespace MumfordUpstream.CubicRelativeTwistFrames

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open CubicRelativeEuler CubicProjectiveTwistFrames CubicProjectiveTwistFrameEvaluation CubicProjectiveOpenTensorSections
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open CoordinateExtensions.MvPolynomial

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
local instance (X : Scheme.{0}) : MonoidalCategory X.Modules := Monoidal.Scheme.Modules.monoidalCategory X

variable (R : Type) [CommRing R]

private abbrev nativeFrame (i : Fin 5) (d : ℤ) :=
  TwistPowers.MvPolynomial.coordinateHyperplaneTwistTrivialization (R := R) i 0 d

abbrev relativeOverlap (i k : Fin 5) : (relativeProjectiveFour R).Opens := coordinateOpenOverlap (R := R) i k

def relativeTwistFrameSection (i : Fin 5) (d : ℤ) : Γ(relativeTwist R d, relativeChart R i) :=
  unitFrameSection (relativeTwist R d) (relativeChart R i) (nativeFrame R i d)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
theorem relativeTwistFrameSection_transition (i k : Fin 5) (d : ℤ) :
    (relativeTwist R d).presheaf.map
      (homOfLE (coordinateOpenOverlap_le_right (R := R) i k)).op (relativeTwistFrameSection R k d) =
    (show Γ(relativeProjectiveFour R, relativeOverlap R i k) from (coordinateOpenTransitionUnit (R := R) i k ^ d).val) •
      (show Γ(relativeTwist R d, relativeOverlap R i k) from
        (relativeTwist R d).presheaf.map
          (homOfLE (coordinateOpenOverlap_le_left (R := R) i k)).op (relativeTwistFrameSection R i d)) := by
  let W := relativeOverlap R i k
  let M := relativeTwist R d
  let hi := coordinateOpenOverlap_le_left (R := R) i k
  let hk := coordinateOpenOverlap_le_right (R := R) i k
  let e := OpenFrames.Scheme.Modules.restrictOpenTrivialization hi (nativeFrame R i d)
  let g := OpenFrames.Scheme.Modules.restrictOpenTrivialization hk (nativeFrame R k d)
  let u := coordinateOpenTransitionUnit (R := R) i k
  let r : Γ(relativeProjectiveFour R, W) := (u ^ d).val
  have hr : OpenFrames.Scheme.Modules.openTopSection W r =
      (↑(OverlapTopUnit.MvPolynomial.coordinateOpenTransitionTopUnit (R := R) i k ^ d) : Γ(W.toScheme, ⊤)) :=
    congrArg Units.val (map_zpow (Units.map W.topIso.inv.hom.toMonoidHom) u d)
  have hNative : e.hom = g.hom ≫ UnitScalar.unitEndomorphismOfTopSection
      (OpenFrames.Scheme.Modules.openTopSection W r) :=
    (IntegerTwistTransitions.MvPolynomial.coordinateHyperplaneTwistTrivialization_restrict_transition
      (R := R) i k 0 d).trans (congrArg (fun z => g.hom ≫ UnitScalar.unitEndomorphismOfTopSection z) hr.symm)
  exact unitFrameSection_restrict_scale M hi hk (nativeFrame R i d) (nativeFrame R k d) r hNative

set_option backward.isDefEq.respectTransparency false in
theorem relativeTwistFrameSection_top (i : Fin 5) (d : ℤ) :
    (nativeFrame R i d).hom.val.app (op (⊤ : (relativeChart R i).toScheme.Opens))
      ((relativeTwist R d).presheaf.map (eqToHom (relativeChart R i).ι_image_top).op
        (relativeTwistFrameSection R i d)) = (1 : Γ((relativeChart R i).toScheme, ⊤)) :=
  nativeFrame_top (relativeTwist R d) (relativeChart R i) (nativeFrame R i d)

set_option backward.isDefEq.respectTransparency false in
theorem tensorWithRelativeFrame_bijective (M : (relativeProjectiveFour R).Modules) (i : Fin 5) (d : ℤ) :
    Function.Bijective (fun (m : Γ(M, relativeChart R i)) =>
      TensorSections.tensorSection M (relativeTwist R d) (relativeChart R i) m (relativeTwistFrameSection R i d)) := by
  let U := relativeChart R i
  let T := relativeTwist R d
  let f := U.ι
  let E := nativeFrame R i d
  let top := (⊤ : U.toScheme.Opens)
  let t := relativeTwistFrameSection R i d
  have cast (W : (relativeProjectiveFour R).Opens) (h : W = U)
      (hb : Function.Bijective (fun (x : Γ(M, W)) =>
        TensorSections.tensorSection M T W x (T.presheaf.map (eqToHom h).op t))) :
      Function.Bijective (fun (x : Γ(M, U)) => TensorSections.tensorSection M T U x t) := by
    subst W
    have ht : T.presheaf.map (𝟙 (op U)) t = t :=
      ConcreteCategory.congr_hom (T.presheaf.map_id (op U)) t
    exact (congrArg (fun z : Γ(T, U) =>
      Function.Bijective (fun (x : Γ(M, U)) => TensorSections.tensorSection M T U x z)) ht).mp hb
  exact cast (f ''ᵁ top) U.ι_image_top
    (tensorSection_bijective_of_frame f M T top E (T.presheaf.map (eqToHom U.ι_image_top).op t)
      (relativeTwistFrameSection_top R i d))

#print axioms relativeTwistFrameSection_transition
#print axioms tensorWithRelativeFrame_bijective

end

end MumfordUpstream.CubicRelativeTwistFrames
