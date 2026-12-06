import MumfordUpstream.CubicProjectiveTwistFrames
import MumfordUpstream.CubicProjectiveOpenTensorSections
import OAI.AlgebraicGeometry.SheafCohomology.Projective.FrameSectionComparison

/-! # Evaluation of the chosen twist sections in their native frames -/

namespace MumfordUpstream.CubicProjectiveTwistFrameEvaluation

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite
open CubicProjectiveKoszul CubicProjectiveVanishing CubicProjectiveTwistFrames
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open CubicProjectiveOpenTensorSections

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
local instance (X : Scheme.{0}) : MonoidalCategory X.Modules := Monoidal.Scheme.Modules.monoidalCategory X

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem nativeFrame_top {X : Scheme.{0}} (M : X.Modules) (U : X.Opens)
    (e : M.restrict U.ι ≅ Invertible.Scheme.Modules.unitObj U.toScheme) :
    let u := Invertible.Scheme.Modules.overTrivializationOfRestrictIso M U e
    let t := FrameSections.overTrivializationSection M U u 1
    e.hom.val.app (op (⊤ : U.toScheme.Opens)) (M.presheaf.map (eqToHom U.ι_image_top).op t) =
      (1 : Γ(U.toScheme, ⊤)) := by
  dsimp only
  let u := Invertible.Scheme.Modules.overTrivializationOfRestrictIso M U e
  let V := U.overEquivalence.symm.functor.obj (⊤ : U.toScheme.Opens)
  let k : V ⟶ Over.mk (𝟙 U) := Over.mkIdTerminal.from V
  let t := FrameSections.overTrivializationSection M U u 1
  let s := M.presheaf.map (eqToHom U.ι_image_top).op t
  have hTop := FrameSectionComparison.restrictTrivializationOfOverIso_hom_top_apply M U u s
  have hu := OpenFrames.restrictTrivializationOfOverTrivializationOfRestrictIso M U e
  have h' : ((Scheme.Modules.overFunctorEquiv U).inv.app M).val.app (op ⊤) s =
      (M.over U).val.map k.op t := by
    change M.presheaf.map (eqToHom U.ι_image_top).op t = M.presheaf.map k.left.op t
    exact congrArg (fun j => M.presheaf.map j t) (Subsingleton.elim _ _)
  have hCoef := FrameSections.overTrivializationSection_coefficient M U u (1 : Γ(X, U))
  have hn := PresheafOfModules.naturality_apply u.hom.val k.op t
  have h₁ : u.hom.val.app (op V) ((M.over U).val.map k.op t) =
      (X.ringCatSheaf.over U).obj.map k.op 1 :=
    hn.trans (congrArg ((X.ringCatSheaf.over U).obj.map k.op) hCoef)
  have hone : (X.ringCatSheaf.over U).obj.map k.op 1 = 1 :=
    map_one ((X.ringCatSheaf.over U).obj.map k.op).hom
  exact (congrArg (fun z => z.hom.val.app (op (⊤ : U.toScheme.Opens)) s) hu.symm).trans
    (hTop.trans ((congrArg (u.hom.val.app (op V)) h').trans (h₁.trans hone)))

set_option backward.isDefEq.respectTransparency false in
theorem twistFrameSection_top (i : Fin 5) (d : ℤ) :
    (TwistPowers.MvPolynomial.coordinateHyperplaneTwistTrivialization (R := ℂ) i 0 d).hom.val.app
      (op (⊤ : (chart i).toScheme.Opens))
      ((projectiveFourSpaceTwist d).presheaf.map (eqToHom (chart i).ι_image_top).op (twistFrameSection i d)) =
      (1 : Γ((chart i).toScheme, ⊤)) :=
  nativeFrame_top (projectiveFourSpaceTwist d) (chart i)
    (TwistPowers.MvPolynomial.coordinateHyperplaneTwistTrivialization (R := ℂ) i 0 d)

set_option backward.isDefEq.respectTransparency false in
theorem tensorWithTwistFrame_bijective (M : projectiveFourSpace.Modules) (i : Fin 5) (d : ℤ) :
    Function.Bijective (fun (m : Γ(M, chart i)) =>
      TensorSections.tensorSection M (projectiveFourSpaceTwist d) (chart i) m (twistFrameSection i d)) := by
  let U := chart i
  let T := projectiveFourSpaceTwist d
  let f := U.ι
  let E := TwistPowers.MvPolynomial.coordinateHyperplaneTwistTrivialization (R := ℂ) i 0 d
  let top := (⊤ : U.toScheme.Opens)
  let t := twistFrameSection i d
  have cast (W : projectiveFourSpace.Opens) (h : W = U)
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
      (twistFrameSection_top i d))

#print axioms twistFrameSection_top
#print axioms tensorWithTwistFrame_bijective

end

end MumfordUpstream.CubicProjectiveTwistFrameEvaluation
