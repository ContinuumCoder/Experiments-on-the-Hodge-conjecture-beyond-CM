import MumfordUpstream.CubicProjectiveAmbientContraction
import MumfordUpstream.CubicProjectiveCechAgreement
import MumfordUpstream.CubicProjectiveExteriorSectionsIso
import MumfordUpstream.CubicProjectiveFreeSectionDetection
import MumfordUpstream.CubicProjectiveGlobalContractions
import MumfordUpstream.CubicProjectiveTwistFrameEvaluation
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.IsoImage

/-! # The four surviving global columns give the native chart frame -/

namespace MumfordUpstream.CubicProjectiveColumnBasis

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open CubicProjectiveAmbientContraction CubicProjectiveCechAgreement
open CubicProjectiveEulerCharts CubicProjectiveExteriorSections CubicProjectiveExteriorSectionsIso
open CubicProjectiveForms CubicProjectiveFreeSections CubicProjectiveFreeSectionDetection
open CubicProjectiveGlobalContractions CubicProjectiveKoszul CubicProjectiveOpenTensorSections
open CubicProjectiveTensorSectionLinear CubicProjectiveTensorUnit
open CubicProjectiveTwistFrameEvaluation CubicProjectiveTwistFrames CubicProjectiveVanishing
open Mumford.ProjectiveExteriorContraction
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
local instance (X : Scheme.{0}) : MonoidalCategory X.Modules := Monoidal.Scheme.Modules.monoidalCategory X
local instance (X : Scheme.{0}) : HasFiniteBiproducts X.Modules := Abelian.hasFiniteBiproducts

private abbrev M := Exterior.ModuleSheaf.exteriorFormsModuleSheaf projectiveFourOver 3
private abbrev T := projectiveFourSpaceTwist 4
private abbrev O := Line.Bundles.structureModule projectiveFourSpace

private def untwistedChartFrame (i : Fin 5) :
    M.restrict (chart i).ι ≅
      SheafOfModules.free (R := (chart i).toScheme.ringCatSheaf) (Set.powersetCard (ChartIndex i) 3) := by
  let e := affineChartIso i
  let f := (chart i).ι
  let F := Scheme.Modules.restrictFunctor e.inv
  let J := Set.powersetCard (ChartIndex i) 3
  let K := SheafOfModules.free (R := (chartAffineOver i).left.ringCatSheaf) J
  exact (LineBundle.IsoImage.restrictFunctorInverseIso e.symm).symm.app (M.restrict f) ≪≫
    F.mapIso ((Scheme.Modules.restrictFunctorComp e.hom f).symm.app M) ≪≫
    F.mapIso (affineChartExteriorFrame i 3).symm ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback e.inv).app K ≪≫ freePullbackIso e.inv J

def quarticChartFrame (i : Fin 5) :
    projectiveThreeFormsQuarticTwist.restrict (chart i).ι ≅
      SheafOfModules.free (R := (chart i).toScheme.ringCatSheaf) (Set.powersetCard (ChartIndex i) 3) := by
  let f := (chart i).ι
  exact restrictTensorSectionIso f M T ≪≫
    (Iso.refl (M.restrict f) ⊗ᵢ
      TwistPowers.MvPolynomial.coordinateHyperplaneTwistTrivialization (R := ℂ) i 0 4) ≪≫
    tensorStructureUnitIso (M.restrict f) ≪≫ untwistedChartFrame i

def globalContractionComplement (i : Fin 5) :
    SheafOfModules.free (R := projectiveFourSpace.ringCatSheaf) (ChartIndex i) ⟶ projectiveThreeFormsQuarticTwist :=
  Sigma.desc (fun j : ChartIndex i => globalContractionColumn j.val)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem globalContractionComplement_chartEvaluation (i : Fin 5) :
    Function.Bijective ((sectionEvaluation projectiveFourSpace (chart i)).map (globalContractionComplement i)) := by
  let U := chart i
  let F := sectionEvaluation projectiveFourSpace U
  let C := finiteFreeSectionsLinearEquiv projectiveFourSpace U (ChartIndex i)
  let S : ChartIndex i → projectiveFourSpace.Modules := fun _ => O
  let L₀ := nativeExteriorSectionLinearMap projectiveFourOver 3 U
  let L₁ := tensorSectionLinearLeft M T U (twistFrameSection i 4)
  let c (j : ChartIndex i) := coordinateContraction ℂ (CubicProjectiveAmbientCharts.ambientCoordinate i) (Pi.single j.val 1) i
  have hEval (x : F.obj (∐ S)) : F.map (globalContractionComplement i) x =
      ∑ j : ChartIndex i, (C x j) • localContractionColumn i j.val := by
    have hx : (∑ j : ChartIndex i, F.map (Sigma.ι S j) (C x j)) = x :=
      AdditiveCoproductMatrix.additiveCoproduct_sum_components F S x
    let g := F.map (globalContractionComplement i)
    calc
      _ = g (∑ j : ChartIndex i, F.map (Sigma.ι S j) (C x j)) := congrArg g hx.symm
      _ = ∑ j : ChartIndex i, g (F.map (Sigma.ι S j) (C x j)) := map_sum g.hom _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        have hcomp : F.map (Sigma.ι S j) ≫ g = F.map (globalContractionColumn j.val) :=
          (F.map_comp _ _).symm.trans (congrArg F.map (Sigma.ι_comp_desc (fun l : ChartIndex i => globalContractionColumn l.val) j))
        have hScale := (F.map (globalContractionColumn j.val)).hom.map_smul (C x j) (1 : Γ(projectiveFourSpace, U))
        have hOne : (C x j) • (show F.obj (S j) from (1 : Γ(projectiveFourSpace, U))) = C x j := by
          change (C x j) * (1 : Γ(projectiveFourSpace, U)) = C x j
          exact mul_one _
        exact (ConcreteCategory.congr_hom hcomp (C x j)).trans
          ((congrArg (F.map (globalContractionColumn j.val)) hOne.symm).trans
            (hScale.trans (congrArg (fun a : Γ(projectiveThreeFormsQuarticTwist, U) => (C x j) • a)
              (globalContractionColumn_app i j.val))))
  have hComp (x : F.obj (∐ S)) :
      L₁ (L₀ (ambientComplementContraction i (C x))) =
        ∑ j : ChartIndex i, (C x j) • localContractionColumn i j.val := by
    let v : ChartIndex i → CubicProjectiveAmbientCharts.ambientChartAlgebra i := C x
    have h₀ := ambientComplementContraction_columns i v
    calc
      _ = L₁ (L₀ (∑ j : ChartIndex i, v j • c j)) := congrArg (fun z => L₁ (L₀ z)) h₀
      _ = L₁ (∑ j : ChartIndex i, L₀ (v j • c j)) := congrArg L₁ (map_sum L₀ _ _)
      _ = ∑ j : ChartIndex i, L₁ (L₀ (v j • c j)) := map_sum L₁ _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        exact (congrArg L₁ (L₀.map_smul _ _)).trans (L₁.map_smul _ _)
  have hfun : (fun x : F.obj (∐ S) => F.map (globalContractionComplement i) x) =
      fun x => L₁ (L₀ (ambientComplementContraction i (C x))) :=
    funext (fun x => (hEval x).trans (hComp x).symm)
  change Function.Bijective (fun x : F.obj (∐ S) => F.map (globalContractionComplement i) x)
  rw [hfun]
  exact (tensorWithTwistFrame_bijective M i 4).comp
    ((projectiveChartNativeExteriorSection_bijective i 3).comp
      ((ambientComplementContraction_bijective i).comp C.bijective))

set_option backward.isDefEq.respectTransparency false in
theorem globalContractionComplement_restrict_isIso (i : Fin 5) :
    IsIso ((Scheme.Modules.restrictFunctor (chart i).ι).map (globalContractionComplement i)) := by
  let U := chart i
  let K := SheafOfModules.free (R := projectiveFourSpace.ringCatSheaf) (ChartIndex i)
  let eK := (Scheme.Modules.restrictFunctorIsoPullback U.ι).app K ≪≫ freePullbackIso U.ι (ChartIndex i)
  refine isIso_of_bijective_top_of_free_frames eK (quarticChartFrame i) _ ?_
  let g := globalContractionComplement i
  change Function.Bijective (g.val.app (op (U.ι ''ᵁ ⊤)))
  exact (congrArg (fun W : projectiveFourSpace.Opens => Function.Bijective (g.val.app (op W)))
    U.ι_image_top.symm).mp (globalContractionComplement_chartEvaluation i)

theorem globalContractionComplement_pullback_isIso (i : Fin 5) :
    IsIso ((Scheme.Modules.pullback (chart i).ι).map (globalContractionComplement i)) :=
  (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback (chart i).ι)
    (globalContractionComplement i)).mp (globalContractionComplement_restrict_isIso i)

#print axioms globalContractionComplement_chartEvaluation
#print axioms globalContractionComplement_pullback_isIso

end

end MumfordUpstream.CubicProjectiveColumnBasis
