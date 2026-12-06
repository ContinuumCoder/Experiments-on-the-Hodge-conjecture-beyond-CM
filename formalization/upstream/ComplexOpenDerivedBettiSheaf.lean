import MumfordUpstream.ComplexOpenBettiCohomologySheaf
import MumfordUpstream.ComplexSheafPushforwardComparison

/-! The cohomology sheaf of the ordinary derived direct image,
expressed by sheafifying Betti groups on open inverse images. -/

namespace MumfordUpstream.ComplexOpenBettiCohomologySheaf

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open MumfordUpstream.ComplexSupportInjective MumfordUpstream.ComplexSingularSupportDerived
open MumfordUpstream.LocalSupportInjective (openPushforward_quasiIso_of_flasque)
open MumfordUpstream.FlasqueSectionTruncation
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Support
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℂ
private abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev F := sheafForget
private abbrev e := ComplexShape.embeddingUpNat
local instance (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev H (X : TopCat.{0}) (n : ℤ) := DerivedCategory.Plus.homologyFunctor (A X) n

local instance (X : TopCat.{0}) : HasSheafify (J X) C := by
  let : PreservesFilteredColimitsOfSize.{0, 0} (forget C) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

private abbrev B (X : TopCat.{0}) (U : Opens X) :=
  ((F X).mapHomologicalComplex (.up ℕ)).obj (openSingularComplex U.inclusion')

private def openBettiComplex (X : TopCat.{0}) (U : Opens X) : CochainComplex.Plus (A X) :=
  ⟨(B X U).extend e,⟨0,inferInstance⟩⟩

private abbrev P {X : TopCat.{0}} (U : Opens X) := complexSupportPushforward U.inclusion'
local instance {X : TopCat.{0}} (U : Opens X) : (P U).Additive := complexSupportPushforward_additive U.inclusion'

private def bettiToDirectImageComplex (X : TopCat.{0}) (U : Opens X)
    [StronglyLocallyContractibleSpace (U : Type)] :
    openBettiComplex X U ⟶ directImageOpenInjectiveComplex X U := by
  let V := TopCat.of U
  let K := SheafResolution.singularSheafComplex V
  let b := (NatIso.mapHomologicalComplex
    (MumfordUpstream.ComplexSheafPushforwardComparison.pushforwardUnderlyingIso U.inclusion') (.up ℕ)).app K
  let c := complexSupportPushedExtension U.inclusion' (complexSingularAbsoluteNatComplex V)
  let a := ((P U).mapHomologicalComplex (.up ℤ)).map (complexSingularToInjective V)
  exact ⟨extendMap b.hom e ≫ c.inv ≫ a⟩

private theorem bettiToDirectImageComplex_quasiIso (X : TopCat.{0}) (U : Opens X)
    [MetrizableSpace (U : Type)] [StronglyLocallyContractibleSpace (U : Type)] :
    QuasiIso (bettiToDirectImageComplex X U).hom := by
  let V := TopCat.of U
  let K := SheafResolution.singularSheafComplex V
  let b := (NatIso.mapHomologicalComplex
    (MumfordUpstream.ComplexSheafPushforwardComparison.pushforwardUnderlyingIso U.inclusion') (.up ℕ)).app K
  let c := complexSupportPushedExtension U.inclusion' (complexSingularAbsoluteNatComplex V)
  let a := complexSingularToInjective V
  let : QuasiIso a := complexSingularToInjective_quasiIso V
  let : (complexConstantInjectiveComplex V).IsStrictlyGE 0 := complexConstantInjectiveComplex_isStrictlyGE V
  let : (complexSingularAbsoluteComplex V).obj.IsStrictlyGE 0 := by
    change CochainComplex.IsStrictlyGE ((complexSingularAbsoluteNatComplex V).extend e) 0
    infer_instance
  let : QuasiIso (((P U).mapHomologicalComplex (.up ℤ)).map a) :=
    openPushforward_quasiIso_of_flasque U a 0 0
      (MumfordUpstream.absoluteAdditiveSingularComplex_isFlasque V ℂ)
      (fun n => @InjectiveFlasque.TopCat.injective_isFlasque V _ (complexConstantInjectiveComplex_injective V n))
  let : IsIso (extendMap b.hom e) := inferInstanceAs
    (IsIso ((ComplexShape.Embedding.extendFunctor e (A X)).map b.hom))
  change QuasiIso (extendMap b.hom e ≫ c.inv ≫ ((P U).mapHomologicalComplex (.up ℤ)).map a)
  infer_instance

private def bettiToOrdinaryOpen (X : TopCat.{0}) (U : Opens X)
    [MetrizableSpace (U : Type)] [StronglyLocallyContractibleSpace (U : Type)] :
    (Q X).obj (openBettiComplex X U) ≅ (ordinaryLocalizationTriangle X U).obj₂ := by
  let b := bettiToDirectImageComplex X U
  let a : restrictedAmbientOpenComplex X U ⟶ directImageOpenInjectiveComplex X U :=
    ⟨ambientRestrictionDirectImageComparison X U⟩
  let qb := Localization.inverts (Q X) (CochainComplex.Plus.quasiIso _) b
    (bettiToDirectImageComplex_quasiIso X U)
  let qa := Localization.inverts (Q X) (CochainComplex.Plus.quasiIso _) a
    (ambientRestrictionDirectImageComparison_quasiIso X U)
  exact @asIso _ _ _ _ ((Q X).map b) qb ≪≫ (@asIso _ _ _ _ ((Q X).map a) qa).symm ≪≫
    (Arrow.rightFunc (C := DerivedCategory.Plus (A X))).mapIso (additiveLocalizationArrowIso X U)

private def homologyModelIso (X : TopCat.{0}) (K : CochainComplex.Plus (A X)) (n : ℤ) :
    (H X n).obj ((Q X).obj K) ≅ K.obj.homology n :=
  (DerivedCategory.homologyFunctor (A X) n).mapIso ((DerivedCategory.Plus.QCompιIso (A X)).app K) ≪≫
    (DerivedCategory.homologyFunctorFactors (A X) n).app K.obj

/-- The comparison with ordinary open Betti sheafification on the
actual additive derived target of localization. -/
def ordinaryOpenBettiCohomologySheafIso (X : TopCat.{0}) (U : Opens X)
    [MetrizableSpace (U : Type)] [StronglyLocallyContractibleSpace (U : Type)] (n : ℕ) :
    (F X).obj ((presheafToSheaf (J X) C).obj (openBettiCohomologyPresheaf U.inclusion' n)) ≅
      (H X (n : ℤ)).obj (ordinaryLocalizationTriangle X U).obj₂ := by
  let : MetrizableSpace ((Opens.toTopCat X).obj U) := inferInstanceAs (MetrizableSpace (U : Type))
  let K := openSingularComplex U.inclusion'
  let H₀ := (B X U).extendHomologyIso e (j := n) (j' := (n : ℤ)) rfl
  let H₁ := (homologyModelIso X (openBettiComplex X U) (n : ℤ)).symm
  exact (F X).mapIso (openBettiCohomologySheafIso U.inclusion' n) ≪≫
    ((K.sc n).mapHomologyIso (F X)).symm ≪≫ H₀.symm ≪≫ H₁ ≪≫
    (H X (n : ℤ)).mapIso (bettiToOrdinaryOpen X U)

#print axioms ordinaryOpenBettiCohomologySheafIso

end
end MumfordUpstream.ComplexOpenBettiCohomologySheaf
