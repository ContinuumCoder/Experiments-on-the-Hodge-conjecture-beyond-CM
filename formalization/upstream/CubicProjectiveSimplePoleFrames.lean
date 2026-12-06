import MumfordUpstream.CubicProjectiveSimplePoleMorphisms
import MumfordUpstream.CubicProjectiveAbsoluteSections
import MumfordUpstream.CubicProjectiveCechAgreement
import MumfordUpstream.CubicProjectiveFreeSectionDetection

/-! # The vertical section and the four nonpivot columns give the native frame -/

namespace MumfordUpstream.CubicProjectiveSimplePoleFrames

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open CubicProjectiveAbsoluteCharts CubicProjectiveAbsoluteSections CubicProjectiveCechAgreement CubicProjectiveExteriorSections
open CubicProjectiveFreeSections CubicProjectiveFreeSectionDetection CubicProjectiveOpenTensorSections
open CubicProjectiveSimplePoleMorphisms CubicProjectiveSimplePoleSections CubicProjectiveSimplePoleLocalFrames
open CubicProjectiveSimplePoleOverlaps CubicProjectiveSimplePoleRelation CubicProjectiveTensorSectionLinear CubicProjectiveTensorUnit
open CubicRelativeEuler CubicRelativeCoordinateFrames CubicRelativeTwistFrames
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
local instance (X : Scheme.{0}) : MonoidalCategory X.Modules := Monoidal.Scheme.Modules.monoidalCategory X
local instance (X : Scheme.{0}) : HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts

variable {R : Type} [CommRing R] [Algebra ℂ R]

private abbrev X := relativeProjectiveFour R
private abbrev O := Line.Bundles.structureModule (relativeProjectiveFour R)

def frameColumn (F : AbsoluteCoordinateFrames R) (i : Fin 5) (j : Fin 5) :
    O (R := R) ⟶ nestedTarget R :=
  Fin.cases (nestedVertical F) (fun p => coordinateSection R i ≫ nestedHorizontal F (i.succAbove p)) j

def frameComparison (F : AbsoluteCoordinateFrames R) (i : Fin 5) :
    SheafOfModules.free (R := (relativeProjectiveFour R).ringCatSheaf) (Fin 5) ⟶ nestedTarget R :=
  Sigma.desc (frameColumn F i)

set_option backward.isDefEq.respectTransparency false in
private theorem frameColumn_app (F : AbsoluteCoordinateFrames R) (i j : Fin 5) :
    (frameColumn F i j).app (homogeneousChart R i) (1 : Γ(relativeProjectiveFour R, homogeneousChart R i)) =
      localNestedVolume i (volumeFrame F i j) := by
  refine Fin.cases ?_ (fun p => ?_) j
  · change (nestedVertical F).app (homogeneousChart R i) (1 : Γ(relativeProjectiveFour R, homogeneousChart R i)) = _
    rw [nestedVertical_app, volumeFrame_vertical]
    rfl
  · change (coordinateSection R i ≫ nestedHorizontal F (i.succAbove p)).app (homogeneousChart R i)
        (1 : Γ(relativeProjectiveFour R, homogeneousChart R i)) = _
    rw [nestedHorizontal_app, volumeFrame_horizontal]
    rfl

def nestedChartFrame (F : AbsoluteCoordinateFrames R) (i : Fin 5) :
    (nestedTarget R).restrict (homogeneousChart R i).ι ≅
      SheafOfModules.free (R := (homogeneousChart R i).toScheme.ringCatSheaf) (Set.powersetCard (Fin 5) 4) := by
  let U := homogeneousChart R i
  let f := U.ι
  let M := absoluteForms R
  let T := relativeTwist R 4
  let P := (positiveBundle R).sheaf
  let Q := twistedAbsoluteForms R 4
  exact restrictTensorSectionIso f P Q ≪≫
    ((coordinateFrameIso R i ≪≫ (TensorSections.monoidalUnitObjIso U.toScheme).symm) ⊗ᵢ Iso.refl (Q.restrict f)) ≪≫
    λ_ (Q.restrict f) ≪≫ restrictTensorSectionIso f M T ≪≫
    (Iso.refl (M.restrict f) ⊗ᵢ TwistPowers.MvPolynomial.coordinateHyperplaneTwistTrivialization (R := R) i 0 4) ≪≫
    tensorStructureUnitIso (M.restrict f) ≪≫ nativeAbsoluteChartFrame F i 4

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 750000 in
theorem frameComparison_chartEvaluation (F : AbsoluteCoordinateFrames R) (i : Fin 5) :
    Function.Bijective ((sectionEvaluation (relativeProjectiveFour R) (homogeneousChart R i)).map (frameComparison F i)) := by
  let U := homogeneousChart R i
  let X := relativeProjectiveFour R
  let E := sectionEvaluation X U
  let C := finiteFreeSectionsLinearEquiv X U (Fin 5)
  let S : Fin 5 → X.Modules := fun _ => O (R := R)
  let L₀ : Forms (absoluteChartRing R i) 4 →ₗ[Γ(X, U)] Γ(absoluteForms R, U) :=
    nativeExteriorSectionLinearMap (chartModelOverComplex R) 4 U
  let L₁ := tensorSectionLinearLeft (absoluteForms R) (relativeTwist R 4) U (relativeTwistFrameSection R i 4)
  let L₂ := tensorSectionLinearRight (positiveBundle R).sheaf (twistedAbsoluteForms R 4) U (coordinateFrameSection R i)
  let b := volumeFrame F i
  let g := E.map (frameComparison F i)
  have hEval (x : E.obj (∐ S)) : g x = ∑ j : Fin 5, (C x j) • localNestedVolume i (b j) := by
    have hx : (∑ j : Fin 5, E.map (Sigma.ι S j) (C x j)) = x :=
      AdditiveCoproductMatrix.additiveCoproduct_sum_components E S x
    calc
      _ = g (∑ j : Fin 5, E.map (Sigma.ι S j) (C x j)) := congrArg g hx.symm
      _ = ∑ j : Fin 5, g (E.map (Sigma.ι S j) (C x j)) := map_sum g.hom _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        have hcomp : E.map (Sigma.ι S j) ≫ g = E.map (frameColumn F i j) :=
          (E.map_comp _ _).symm.trans (congrArg E.map (Sigma.ι_comp_desc (frameColumn F i) j))
        have hScale := (E.map (frameColumn F i j)).hom.map_smul (C x j) (1 : Γ(X, U))
        have hOne : (C x j) • (show E.obj (S j) from (1 : Γ(X, U))) = C x j := by
          change (C x j) * (1 : Γ(X, U)) = C x j
          exact mul_one _
        exact (ConcreteCategory.congr_hom hcomp (C x j)).trans
          ((congrArg (E.map (frameColumn F i j)) hOne.symm).trans
            (hScale.trans (congrArg (fun a : Γ(nestedTarget R, U) => (C x j) • a) (frameColumn_app F i j))))
  have hc (x : E.obj (∐ S)) : b.equivFun.symm (C x) = ∑ j : Fin 5, (C x j) • b j := by
    exact b.equivFun_symm_apply (C x)
  let L := L₂.comp (L₁.comp L₀)
  have hComp (x : E.obj (∐ S)) : L (b.equivFun.symm (C x)) =
      ∑ j : Fin 5, (C x j) • localNestedVolume i (b j) := by
    calc
      _ = L (∑ j : Fin 5, (C x j) • b j) := congrArg L (hc x)
      _ = ∑ j : Fin 5, L ((C x j) • b j) := map_sum L _ _
      _ = _ := Finset.sum_congr rfl (fun j _ => L.map_smul _ _)
  have hfun : (fun x : E.obj (∐ S) => g x) = fun x => L (b.equivFun.symm (C x)) :=
    funext fun x => (hEval x).trans (hComp x).symm
  change Function.Bijective (fun x : E.obj (∐ S) => g x)
  rw [hfun]
  exact (tensorWithCoordinateFrame_bijective R (twistedAbsoluteForms R 4) i).comp
    ((tensorWithRelativeFrame_bijective R (absoluteForms R) i 4).comp
      ((nativeAbsoluteChartExteriorSection_bijective F i 4).comp (b.equivFun.symm.bijective.comp C.bijective)))

set_option backward.isDefEq.respectTransparency false in
theorem frameComparison_restrict_isIso (F : AbsoluteCoordinateFrames R) (i : Fin 5) :
    IsIso ((Scheme.Modules.restrictFunctor (homogeneousChart R i).ι).map (frameComparison F i)) := by
  let U := homogeneousChart R i
  let K := SheafOfModules.free (R := (relativeProjectiveFour R).ringCatSheaf) (Fin 5)
  let eK := (Scheme.Modules.restrictFunctorIsoPullback U.ι).app K ≪≫ freePullbackIso U.ι (Fin 5)
  refine isIso_of_bijective_top_of_free_frames eK (nestedChartFrame F i) _ ?_
  let g := frameComparison F i
  change Function.Bijective (g.val.app (op (U.ι ''ᵁ ⊤)))
  exact (congrArg (fun W : (relativeProjectiveFour R).Opens => Function.Bijective (g.val.app (op W)))
    U.ι_image_top.symm).mp (frameComparison_chartEvaluation F i)

theorem frameComparison_pullback_isIso (F : AbsoluteCoordinateFrames R) (i : Fin 5) :
    IsIso ((Scheme.Modules.pullback (homogeneousChart R i).ι).map (frameComparison F i)) :=
  (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback (homogeneousChart R i).ι)
    (frameComparison F i)).mp (frameComparison_restrict_isIso F i)

#print axioms frameComparison_chartEvaluation
#print axioms frameComparison_pullback_isIso

end

end MumfordUpstream.CubicProjectiveSimplePoleFrames
