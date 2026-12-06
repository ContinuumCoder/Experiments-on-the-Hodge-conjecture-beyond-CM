import MumfordUpstream.CubicProjectiveCechAgreement
import MumfordUpstream.CubicProjectiveEuler
import MumfordUpstream.CubicProjectiveForms
import OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.LineBundle.IsoImage
import OAI.AlgebraicGeometry.SheafCohomology.Projective.PullbackTensorMonoidal

/-! # The local Euler comparison for the sheaf of twisted three-forms -/

namespace MumfordUpstream.CubicProjectiveEulerComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CubicProjectiveKoszul CubicProjectiveVanishing CubicProjectiveEuler
open CubicProjectiveEulerCharts CubicProjectiveForms
open CubicProjectiveCechAgreement
open OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.SheafCohomology
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The native algebraic sheaf `Ω³(3)` on projective four-space. -/
def nativeThreeFormsTwisted : projectiveFourSpace.Modules :=
  Invertible.Scheme.Modules.tensorObj
    (Exterior.ModuleSheaf.exteriorFormsModuleSheaf projectiveFourOver 3) (projectiveFourSpaceTwist 3)

private def affineChartCubicTwistFrame (i : Fin 5) :
    (Scheme.Modules.pullback (affineChartEmbedding i).left).obj (projectiveFourSpaceTwist 3) ≅
      Line.Bundles.structureModule (chartAffineOver i).left := by
  let f := (affineChartIso i).hom
  let g := (chart i).ι
  let T := projectiveFourSpaceTwist 3
  let E := ((Scheme.Modules.restrictFunctorIsoPullback g).symm.app T) ≪≫
    TwistPowers.MvPolynomial.coordinateHyperplaneTwistTrivialization (R := ℂ) i 0 3
  exact ((Scheme.Modules.pullbackComp f g).symm.app T) ≪≫
    (Scheme.Modules.pullback f).mapIso E ≪≫ Line.Bundles.structureModulePullbackIso f

private def affineChartEulerFrame (i : Fin 5) :
    (Scheme.Modules.pullback (affineChartEmbedding i).left).obj twistedEulerCokernel ≅
      SheafOfModules.free (R := (chartAffineOver i).left.ringCatSheaf) (ChartIndex i) := by
  let f := (affineChartIso i).hom
  let g := (chart i).ι
  exact ((Scheme.Modules.pullbackComp f g).symm.app twistedEulerCokernel) ≪≫
    (Scheme.Modules.pullback f).mapIso (twistedEulerCokernel_chartFreeIso i) ≪≫
    freePullbackIso f (ChartIndex i)

private def unitSignIso (X : Scheme.{0}) (n : ℕ) :
    Line.Bundles.structureModule X ≅ Line.Bundles.structureModule X :=
  if Even n then Iso.refl _ else
    ⟨-(𝟙 _), -(𝟙 _), by simp, by simp⟩

private def freeContractionSigns (i : Fin 5) :
    SheafOfModules.free (R := (chartAffineOver i).left.ringCatSheaf) (ChartIndex i) ≅
      SheafOfModules.free (R := (chartAffineOver i).left.ringCatSheaf) (ChartIndex i) := by
  let U : ChartIndex i → (chartAffineOver i).left.Modules :=
    fun _ => Line.Bundles.structureModule (chartAffineOver i).left
  exact Sigma.mapIso (f := U) (g := U) (fun j => unitSignIso _ (contractionParity i j))

/-- On each native polynomial chart the Euler cokernel and the twisted
three-form sheaf have matching coordinate frames, with the signs of
contraction by the oriented coordinate volume form. -/
def affineChartEulerComparison (i : Fin 5) :
    (Scheme.Modules.pullback (affineChartEmbedding i).left).obj twistedEulerCokernel ≅
      (Scheme.Modules.pullback (affineChartEmbedding i).left).obj nativeThreeFormsTwisted := by
  let f := (affineChartEmbedding i).left
  let Y := (chartAffineOver i).left
  let M := Exterior.ModuleSheaf.exteriorFormsModuleSheaf projectiveFourOver 3
  let T := projectiveFourSpaceTwist 3
  let E := (Scheme.Modules.restrictFunctorIsoPullback f).symm.app M
  let W := (Scheme.Modules.pullback f).obj M
  let eTwist : (Scheme.Modules.pullback f).obj nativeThreeFormsTwisted ≅ W :=
    (PullbackTensorMonoidal.Scheme.Modules.pullbackTensorObjIsoOfIsOpenImmersion f M T) ≪≫
      Invertible.Scheme.Modules.tensorObjCongr (Iso.refl W) (affineChartCubicTwistFrame i) ≪≫
      Invertible.Scheme.Modules.tensorObjUnitIso W
  exact affineChartEulerFrame i ≪≫ freeContractionSigns i ≪≫
    (SheafOfModules.freeFunctor (R := Y.ringCatSheaf)).mapIso (Equiv.toIso (coordinateOmission i)) ≪≫
    affineChartExteriorFrame i 3 ≪≫ E.symm ≪≫ eTwist.symm

/-- The free frame for the source on the same native open used for Čech restriction. -/
def chartEulerCokernelFrame (i : Fin 5) :
    twistedEulerCokernel.restrict (chart i).ι ≅
      SheafOfModules.free (R := (chart i).toScheme.ringCatSheaf) (ChartIndex i) :=
  (Scheme.Modules.restrictFunctorIsoPullback (chart i).ι).app twistedEulerCokernel ≪≫
    twistedEulerCokernel_chartFreeIso i

private def restrictionAlongAffineChartIso (i : Fin 5) (M : projectiveFourSpace.Modules) :
    M.restrict (chart i).ι ≅
      (Scheme.Modules.restrictFunctor (affineChartIso i).inv).obj
        ((Scheme.Modules.pullback (affineChartEmbedding i).left).obj M) := by
  let e := affineChartIso i
  let f := (affineChartEmbedding i).left
  let g := (chart i).ι
  let F := Scheme.Modules.restrictFunctor e.inv
  exact (LineBundle.IsoImage.restrictFunctorInverseIso e.symm).symm.app (M.restrict g) ≪≫
    F.mapIso ((Scheme.Modules.restrictFunctorComp e.hom g).symm.app M ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback f).app M)

def chartEulerComparison (i : Fin 5) :
    twistedEulerCokernel.restrict (chart i).ι ≅ nativeThreeFormsTwisted.restrict (chart i).ι :=
  restrictionAlongAffineChartIso i twistedEulerCokernel ≪≫
    (Scheme.Modules.restrictFunctor (affineChartIso i).inv).mapIso (affineChartEulerComparison i) ≪≫
    (restrictionAlongAffineChartIso i nativeThreeFormsTwisted).symm

/-- Compatibility of the two native local maps, tested on the Euler
cokernel's free generators over each pairwise overlap. -/
def ChartAgreement : Prop :=
  OverlapSectionsAgreement chart ChartIndex chartEulerCokernelFrame chartEulerComparison

def eulerComparisonOfChartAgreement (h : ChartAgreement) :
    twistedEulerCokernel ≅ nativeThreeFormsTwisted :=
  glueIsosOfOverlapSections chart chartCover.exists_mem ChartIndex chartEulerCokernelFrame chartEulerComparison h

set_option maxRecDepth 4000 in
theorem nativeThreeFormsTwisted_acyclic_of_chartAgreement (h : ChartAgreement) (n : ℕ) :
    Subsingleton (AffineH.Projective.H nativeThreeFormsTwisted n) := by
  let F := AffineH.Projective.zariskiFunctor projectiveFourSpace n
  let E := F.mapIso (eulerComparisonOfChartAgreement h)
  let : Subsingleton (F.obj twistedEulerCokernel) := twistedEulerCokernel_acyclic n
  constructor
  intro x y
  exact (ConcreteCategory.bijective_of_isIso E.inv).1 (Subsingleton.elim (E.inv x) (E.inv y))

#print axioms nativeThreeFormsTwisted
#print axioms affineChartEulerComparison
#print axioms chartEulerComparison
#print axioms nativeThreeFormsTwisted_acyclic_of_chartAgreement

end

end MumfordUpstream.CubicProjectiveEulerComparison
