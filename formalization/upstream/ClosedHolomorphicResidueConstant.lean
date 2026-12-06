import MumfordUpstream.AdditiveClosedSingleReadout
import MumfordUpstream.AdditiveDerivedConstantComposition
import MumfordUpstream.AnalyticCartierConstantRestriction
import MumfordUpstream.LocallyConstantAbsoluteTarget
import MumfordUpstream.DerivedNatIsoShift
import MumfordUpstream.AdditiveHolomorphicBettiReadout
import MumfordUpstream.AbsoluteHolomorphicBettiCoefficients

/-! The ordinary holomorphic complex on a smooth closed divisor, in
residue degree, gives the closed pushforward of the complex constant sheaf. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MumfordUpstream.ClosedZariskiHypercohomology
open MumfordUpstream.AdditiveClosedSingleReadout
open MumfordUpstream.AbsoluteHolomorphicBettiCoefficients
open MumfordUpstream.ComplexSupportInjective MumfordUpstream.ComplexSingularSupportDerived
open MumfordUpstream.NativeHolomorphicSheafPullback
open MumfordUpstream.PositiveCochainDerivedDirectImage
open MumfordUpstream.LocallyConstantAbsoluteTarget
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2950000

private abbrev B := AddCommGrpCat.{0}
private abbrev S (X : TopCat.{0}) := X.Sheaf B
private abbrev T (V : Over complexBase) : TopCat.{0} := schemeComplexPointsFunctor.obj V
local instance closedHolomorphicResidueCategory (X : TopCat.{0}) : HasDerivedCategory (S X) :=
  HasDerivedCategory.standard _
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := S X)
private abbrev F (X : TopCat.{0}) (n : ℤ) := DerivedCategory.Plus.singleFunctor (S X) n
private abbrev LC (X : TopCat.{0}) := (sheafForget X).obj (locallyConstantSheaf X)
private abbrev C (X : TopCat.{0}) := (constantSheaf (Opens.grothendieckTopology X) B).obj (AddCommGrpCat.of ℂ)

variable (D : Over complexBase) [IsIntegral D.left] [Smooth D.hom]

private abbrev L := positiveComplex (analyticOrdinaryHolomorphicCochains D)

def holomorphicOrdinaryToLocallyConstant :
    (Q (T D)).obj (L D) ≅ (F (T D) 0).obj (LC (T D)) :=
  ordinaryHolomorphicComplexConstantIso D ≪≫ (Q (T D)).mapIso (constantCochainPlusIso D).symm ≪≫
    (Q (T D)).mapIso (absoluteStandardAdditiveCoefficients (T D)) ≪≫
    (F (T D) 0).mapIso ((sheafForget (T D)).mapIso
      (OAI.Analysis.DifferentialForms.Manifold.DeRhamResolution.constantComplexLocallyConstantIsoOn (T D)))

theorem holomorphicOrdinaryToLocallyConstant_augmentation :
    (Q (T D)).map (positiveComplexMap (additiveHolomorphicConstantAugmentation
      (E := RegularSmoothness.NativeModel D) (M := schemeComplexPoints D))) ≫
      (holomorphicOrdinaryToLocallyConstant D).hom =
    (Q (T D)).map (absoluteStandardAdditiveCoefficients (T D)).hom ≫
      (F (T D) 0).map ((sheafForget (T D)).map
        (OAI.Analysis.DifferentialForms.Manifold.DeRhamResolution.constantComplexLocallyConstantIsoOn (T D)).hom) := by
  have h := standardAugmentation_comparison D
  simp only [holomorphicOrdinaryToLocallyConstant,Iso.trans_hom,Functor.mapIso_hom,Functor.mapIso_inv,
    Iso.symm_hom]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, h]
  simp only [Category.assoc,← Functor.map_comp,Iso.hom_inv_id,Functor.map_id,Category.id_comp]

variable {X : TopCat.{0}} (i : T D ⟶ X) (hi : Topology.IsClosedEmbedding i)

private abbrev P := TopCat.Sheaf.pushforward B i
local instance closedHolomorphicResiduePushAdd : (P D i).Additive := ⟨by intros; rfl⟩

private abbrev d := (P D i).rightDerivedFunctorPlus
private abbrev r := (P D i).rightDerivedFunctorPlusUnit

def closedHolomorphicResidueToLocallyConstant :
    (Q X).obj (((P D i).mapCochainComplexPlus.obj (L D))⟦(-1 : ℤ)⟧) ≅
      (F X 1).obj ((P D i).obj (LC (T D))) :=
  let s := shiftFunctor (DerivedCategory.Plus (S X)) (-1 : ℤ)
  let α := @asIso _ _ _ _ ((r D i).app (L D)) (closedPushforward_derivedUnit_isIso i hi (L D))
  ((Q X).commShiftIso (-1 : ℤ)).app _ ≪≫
    s.mapIso (α ≪≫ (d D i).mapIso (holomorphicOrdinaryToLocallyConstant D)) ≪≫
    (((d D i).commShiftIso (-1 : ℤ)).app ((F (T D) 0).obj (LC (T D)))).symm ≪≫
    (d D i).mapIso (((DerivedCategory.Plus.singleFunctors (S (T D))).shiftIso (-1 : ℤ) 1 0 (by decide)).app
      (LC (T D))) ≪≫ (additiveClosedSingleTransport i hi 1).app (LC (T D))

/-- Cohomological placement of the holomorphic coefficient on the divisor. -/
def shiftedHolomorphicOrdinaryToLocallyConstant :
    (Q (T D)).obj ((L D)⟦(-1 : ℤ)⟧) ≅ (F (T D) 1).obj (LC (T D)) :=
  let s := shiftFunctor (DerivedCategory.Plus (S (T D))) (-1 : ℤ)
  ((Q (T D)).commShiftIso (-1 : ℤ)).app (L D) ≪≫
    s.mapIso (holomorphicOrdinaryToLocallyConstant D) ≪≫
    (((DerivedCategory.Plus.singleFunctors (S (T D))).shiftIso (-1 : ℤ) 1 0 (by decide)).app (LC (T D)))

/-- The same line read through the actual pushforward of the shifted
ordinary complex, useful before applying derived global sections. -/
def closedShiftedHolomorphicToLocallyConstant :
    (Q X).obj ((P D i).mapCochainComplexPlus.obj ((L D)⟦(-1 : ℤ)⟧)) ≅
      (F X 1).obj ((P D i).obj (LC (T D))) :=
  let K := (L D)⟦(-1 : ℤ)⟧
  let α := @asIso _ _ _ _ ((r D i).app K) (closedPushforward_derivedUnit_isIso i hi K)
  α ≪≫ (d D i).mapIso (shiftedHolomorphicOrdinaryToLocallyConstant D) ≪≫
    (additiveClosedSingleTransport i hi 1).app (LC (T D))

#print axioms holomorphicOrdinaryToLocallyConstant
#print axioms holomorphicOrdinaryToLocallyConstant_augmentation
#print axioms closedHolomorphicResidueToLocallyConstant
#print axioms closedShiftedHolomorphicToLocallyConstant

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
