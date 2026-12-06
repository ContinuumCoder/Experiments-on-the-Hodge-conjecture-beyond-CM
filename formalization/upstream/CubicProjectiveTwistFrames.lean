import MumfordUpstream.CubicProjectiveOverlap
import MumfordUpstream.CubicProjectiveVanishing
import OAI.AlgebraicGeometry.SheafCohomology.Projective.OverFrameScalarTransfer

/-! # Transition of the ambient sections of the twist frames -/

namespace MumfordUpstream.CubicProjectiveTwistFrames

open AlgebraicGeometry CategoryTheory Opposite
open CubicProjectiveKoszul CubicProjectiveOverlap CubicProjectiveVanishing
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open CoordinateExtensions.MvPolynomial

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev chartTwistFrame (i : Fin 5) (d : ℤ) :=
  TwistPowers.MvPolynomial.coordinateHyperplaneTwistTrivialization (R := ℂ) i 0 d

def unitFrameSection {X : Scheme.{0}} (M : X.Modules) (U : X.Opens)
    (e : M.restrict U.ι ≅ Invertible.Scheme.Modules.unitObj U.toScheme) : Γ(M, U) :=
  FrameSections.overTrivializationSection M U
    (Invertible.Scheme.Modules.overTrivializationOfRestrictIso M U e) 1

set_option backward.isDefEq.respectTransparency false in
/-- Scalar changes of local frames translate into the opposite change of
the corresponding unit sections. -/
theorem unitFrameSection_restrict_scale {X : Scheme.{0}} (M : X.Modules)
    {U V W : X.Opens} (hi : W ≤ U) (hk : W ≤ V)
    (ei : M.restrict U.ι ≅ Invertible.Scheme.Modules.unitObj U.toScheme)
    (ek : M.restrict V.ι ≅ Invertible.Scheme.Modules.unitObj V.toScheme)
    (r : Γ(X, W))
    (hNative : (OpenFrames.Scheme.Modules.restrictOpenTrivialization hi ei).hom =
      (OpenFrames.Scheme.Modules.restrictOpenTrivialization hk ek).hom ≫
        UnitScalar.unitEndomorphismOfTopSection (OpenFrames.Scheme.Modules.openTopSection W r)) :
    M.presheaf.map (homOfLE hk).op (unitFrameSection M V ek) =
      r • (show Γ(M, W) from M.presheaf.map (homOfLE hi).op (unitFrameSection M U ei)) := by
  let e := OpenFrames.Scheme.Modules.restrictOpenTrivialization hi ei
  let g := OpenFrames.Scheme.Modules.restrictOpenTrivialization hk ek
  let E := Invertible.Scheme.Modules.overTrivializationOfRestrictIso M W e
  let G := Invertible.Scheme.Modules.overTrivializationOfRestrictIso M W g
  have hOver : E.hom = G.hom ≫ Dual.SheafOfModules.overUnitScalarEnd X.ringCatSheaf W r :=
    OverFrameScalarTransfer.overTrivializationOfRestrictIso_hom_eq_comp_scalar M W e g r hNative
  have hRestrict (S : X.Opens) (h : W ≤ S)
      (m : M.restrict S.ι ≅ Invertible.Scheme.Modules.unitObj S.toScheme) :
      M.presheaf.map (homOfLE h).op (unitFrameSection M S m) =
        FrameSections.overTrivializationSection M W
          (Invertible.Scheme.Modules.overTrivializationOfRestrictIso M W
            (OpenFrames.Scheme.Modules.restrictOpenTrivialization h m)) 1 := by
    let x := Invertible.Scheme.Modules.overTrivializationOfRestrictIso M S m
    let e' := Dual.SheafOfModules.restrictOverTrivialization X.ringCatSheaf M S
      x (Over.mk (homOfLE h))
    let z := X.presheaf.map (homOfLE h).op 1
    have h₁ : M.presheaf.map (homOfLE h).op (unitFrameSection M S m) =
        FrameSections.overTrivializationSection M W e' z :=
      FrameSections.overTrivializationSection_restrict M h x 1
    have h₂ : z = 1 := map_one (X.presheaf.map (homOfLE h).op).hom
    have h₃ := OpenFrames.Scheme.Modules.overTrivializationOfRestrictOpenTrivialization h m
    exact h₁.trans (congrArg₂ (FrameSections.overTrivializationSection M W) h₃.symm h₂)
  have hI : M.presheaf.map (homOfLE hi).op (unitFrameSection M U ei) =
      FrameSections.overTrivializationSection M W E 1 := hRestrict U hi ei
  have hK : M.presheaf.map (homOfLE hk).op (unitFrameSection M V ek) =
      FrameSections.overTrivializationSection M W G 1 := hRestrict V hk ek
  have hf := FrameSections.overTrivializationSection_eq_of_transition M W E G r r 1 hOver (one_mul r).symm
  have hs : r • FrameSections.overTrivializationSection M W E 1 =
      FrameSections.overTrivializationSection M W E r :=
    (FrameSections.overTrivializationSection_smul M W E r 1).trans
      (congrArg (FrameSections.overTrivializationSection M W E) (mul_one r))
  exact hK.trans (hf.symm.trans (hs.symm.trans (congrArg
    (fun z : Γ(M, W) => r • z) hI.symm)))

/-- The section of `𝒪(d)` that has coordinate (1) in the native frame
on the standard open. -/
def twistFrameSection (i : Fin 5) (d : ℤ) : Γ(projectiveFourSpaceTwist d, chart i) :=
  unitFrameSection (projectiveFourSpaceTwist d) (chart i) (chartTwistFrame i d)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
/-- As sections on the overlap, the right frame is the left multiplied
by the (d)th integral power of the coordinate transition unit. -/
theorem twistFrameSection_transition (i k : Fin 5) (d : ℤ) :
    (projectiveFourSpaceTwist d).presheaf.map
      (homOfLE (coordinateOpenOverlap_le_right (R := ℂ) i k)).op (twistFrameSection k d) =
    (show Γ(projectiveFourSpace, overlap i k) from (transitionUnit i k ^ d).val) •
      (show Γ(projectiveFourSpaceTwist d, overlap i k) from
        (projectiveFourSpaceTwist d).presheaf.map
          (homOfLE (coordinateOpenOverlap_le_left (R := ℂ) i k)).op (twistFrameSection i d)) := by
  let W := overlap i k
  let M := projectiveFourSpaceTwist d
  let hi := coordinateOpenOverlap_le_left (R := ℂ) i k
  let hk := coordinateOpenOverlap_le_right (R := ℂ) i k
  let e := OpenFrames.Scheme.Modules.restrictOpenTrivialization hi (chartTwistFrame i d)
  let g := OpenFrames.Scheme.Modules.restrictOpenTrivialization hk (chartTwistFrame k d)
  let r : Γ(projectiveFourSpace, W) := (transitionUnit i k ^ d).val
  have hr : OpenFrames.Scheme.Modules.openTopSection W r =
      (↑(OverlapTopUnit.MvPolynomial.coordinateOpenTransitionTopUnit (R := ℂ) i k ^ d) : Γ(W.toScheme, ⊤)) := by
    exact congrArg Units.val (map_zpow (Units.map W.topIso.inv.hom.toMonoidHom) (transitionUnit i k) d)
  have hNative : e.hom = g.hom ≫ UnitScalar.unitEndomorphismOfTopSection
      (OpenFrames.Scheme.Modules.openTopSection W r) :=
    (IntegerTwistTransitions.MvPolynomial.coordinateHyperplaneTwistTrivialization_restrict_transition
      (R := ℂ) i k 0 d).trans (congrArg (fun z => g.hom ≫ UnitScalar.unitEndomorphismOfTopSection z) hr.symm)
  exact unitFrameSection_restrict_scale M hi hk (chartTwistFrame i d) (chartTwistFrame k d) r hNative

#print axioms twistFrameSection_transition

end

end MumfordUpstream.CubicProjectiveTwistFrames
