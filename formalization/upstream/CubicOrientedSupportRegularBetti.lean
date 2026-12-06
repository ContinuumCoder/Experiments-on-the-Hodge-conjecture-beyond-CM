import MumfordUpstream.CubicOrientedDeligneComparison
import MumfordUpstream.CubicDeligneRestrictionNormalization
import MumfordUpstream.CubicWitnessInteriorCohomology
import MumfordUpstream.LerayFiberRestrictionGlobalNormalization
import MumfordUpstream.DerivedExactCohomologyFunctor
import MumfordUpstream.CubicGeometricSupportBetti
import MumfordUpstream.RelativeBettiDerivedOpenRestriction
import MumfordUpstream.RationalAdditivePushforwardGlobal

/-! On the regular locus the oriented supported realization reads out
the ordinary Betti restriction of the same intersection class. -/

namespace MumfordUpstream.CubicOrientedDeligneComparison

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves
open Mumford.CurveDerivedPushforward Mumford.LerayFiberRestriction
open Mumford.CurveFiberStalk
open CubicAmbientTopology CubicAmbientSeparation CubicProjectiveTopology
open CubicRegularAmbient CubicSupportDeligneComparison CubicWitnessFiniteAffineAmbient
open AmbientBettiComparison DerivedExactCohomologyFunctor
open CubicGeometricSupportBetti
open RationalAdditivePushforwardGlobal AdditiveOpenGlobalRectangle
open CubicRegularDeligneOrientation
open CubicRelativePurity
open RelativeBettiDerivedOpenRestriction
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible
open OAI.AlgebraicTopology.Sheaf
open Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Q := ModuleCat.{0} ℚ
private abbrev UQ : Q ⥤ Ab := forget₂ _ _
private abbrev S : TopCat.{0} := cubicRegularTop
private abbrev W : TopCat.{0} := ambientRegularTop
private abbrev Z : TopCat.{0} := compactWitnessTop
private abbrev A : TopCat.{0} := ambientTop
private abbrev j := compactWitnessRegularInclusion
private abbrev k := ambientRegularOpen.inclusion'
private abbrev i := regularCubicInclusion
private abbrev f : Z ⟶ A := TopCat.ofHom ⟨witnessInclusion,witnessInclusion_isClosedEmbedding.continuous⟩
private abbrev Γ := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor A
private abbrev U := rationalSheafForget A

local instance rationalDerived (T : TopCat.{0}) : HasDerivedCategory (RationalSheaves T) := HasDerivedCategory.standard _
local instance additiveDerived (T : TopCat.{0}) : HasDerivedCategory (T.Sheaf Ab) := HasDerivedCategory.standard _
local instance ambientRationalDerived : HasDerivedCategory (RationalSheaves A) := HasDerivedCategory.standard _
local instance regularAmbientRationalDerived : HasDerivedCategory (RationalSheaves W) := HasDerivedCategory.standard _
local instance witnessRationalDerived : HasDerivedCategory (RationalSheaves Z) := HasDerivedCategory.standard _
local instance regularWitnessRationalDerived : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance ambientAdditiveDerived : HasDerivedCategory (A.Sheaf Ab) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Q := HasDerivedCategory.standard _
local instance : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance : Γ.Additive := ⟨by intros; rfl⟩
local instance : U.Additive := rationalSheafForgetAdditive A

private abbrev P := U.rightDerivedFunctorPlus
private abbrev G := Γ.rightDerivedFunctorPlus
private abbrev H := DerivedCategory.Plus.homologyFunctor Ab 6
private abbrev B := G ⋙ H
private abbrev J (T : TopCat.{0}) (n : ℤ) := rationalHypercohomology T n
private abbrev t := DerivedCategory.Plus.TStructure.t (C := RationalSheaves A)
private abbrev tAb := DerivedCategory.Plus.TStructure.t (C := A.Sheaf Ab)
private abbrev T := (DerivedCategory.Plus.singleFunctor (RationalSheaves W) 2).obj
  ((rationalSheafPushforward i).obj (constantRationalSheaf S))
private abbrev M := (derivedRationalPushforward k).obj T
private abbrev D := (derivedRationalPushforward f).obj (compactWitnessDeligneComplex⟦(-2 : ℤ)⟧)
private abbrev N := (tAb.truncLE 5).obj compactCubicAdditiveSupportModel
private abbrev a : D ⟶ M := rationalOpenSupportDeligneIso.inv ≫ (t.truncLEι 5).app M
private abbrev s : compactWitnessDeligneComplex ⟶ directImageConstant j :=
  (DerivedCategory.Plus.TStructure.t.truncLEι 3).app (directImageConstant j)

local instance : T2Space CompactWitness :=
  letI : T2Space CompactAmbient := compactAmbient_t2Space
  witnessInclusion_isClosedEmbedding.isEmbedding.t2Space
local instance : MetrizableSpace S := by
  let : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace
  let : MetrizableSpace CompactWitness := witnessInclusion_isClosedEmbedding.isEmbedding.metrizableSpace
  change MetrizableSpace compactWitnessRegularOpen
  infer_instance
local instance : ChartedSpace (RegularSmoothness.NativeModel witnessOriginalRegularOver) S :=
  witnessOriginalRegularPointHomeomorph.symm.chartedSpace
local instance : LocallyPathConnectedSpace S :=
  locallyPathConnectedSpace_of_chartedSpace (RegularSmoothness.NativeModel witnessOriginalRegularOver) S
local instance : StronglyLocallyContractibleSpace S :=
  stronglyLocallyContractibleSpace_of_chartedSpace (RegularSmoothness.NativeModel witnessOriginalRegularOver) S

private def I : InjectiveResolution (constantRationalSheaf S) :=
  injectiveResolution (constantRationalSheaf S)

private def scalarIso (K : DerivedCategory.Plus (RationalSheaves A)) :
    B.obj (P.obj K) ≅ UQ.obj ((J A 6).obj K) :=
  H.mapIso ((forgetDerivedGammaIso A).app K).symm ≪≫
    (derivedExactCohomologyNatIso UQ 6).app ((derivedRationalGlobalSections A).obj K)

private theorem scalarIso_naturality {K L : DerivedCategory.Plus (RationalSheaves A)} (m : K ⟶ L) :
    B.map (P.map m) ≫ (scalarIso L).hom = (scalarIso K).hom ≫ UQ.map ((J A 6).map m) := by
  let d := (forgetDerivedGammaIso A).inv
  let F := derivedRationalGlobalSections A
  let b := (derivedExactCohomologyNatIso UQ 6).hom
  have hd : G.map (P.map m) ≫ d.app L = d.app K ≫ UQ.rightDerivedFunctorPlus.map (F.map m) :=
    d.naturality m
  have hb : H.map (UQ.rightDerivedFunctorPlus.map (F.map m)) ≫ b.app (F.obj L) =
      b.app (F.obj K) ≫ UQ.map ((DerivedCategory.Plus.homologyFunctor Q 6).map (F.map m)) :=
    b.naturality (F.map m)
  change H.map (G.map (P.map m)) ≫ H.map (d.app L) ≫ b.app (F.obj L) =
    (H.map (d.app K) ≫ b.app (F.obj K)) ≫ _
  rw [← H.map_comp_assoc,hd,H.map_comp_assoc,hb,Category.assoc]
  rfl

private def readout (K : DerivedCategory.Plus (RationalSheaves Z)) :
    (J A 6).obj ((derivedRationalPushforward f).obj (K⟦(-2 : ℤ)⟧)) ≅ (J Z 4).obj K :=
  rationalClosedShiftGlobalIso f K

private abbrev absolute := (hypercohomology_pushforwardIso j 4 (constantRationalComplex S)) ≪≫
  (totalBettiSheafIso j I 4).symm

private def regularRationalReadout :
    (J A 6).obj M ≅ Basic.singularCohomology (ModuleCat.of ℚ ℚ) S 4 :=
  (J A 6).mapIso (rationalFullSupportIsoOfRegularSquare i k j f
    regularCubicInclusion_isClosedEmbedding regularCubicInclusion_square) ≪≫
    readout (directImageConstant j) ≪≫ absolute

/-- The oriented global supported model of the intersection class. -/
def compactOrientedSupportIH4Iso : B.obj N ≅ UQ.obj compactWitnessIH4 :=
  B.mapIso compactCubicOrientedAdditiveDeligneIso ≪≫ scalarIso D ≪≫ UQ.mapIso (readout compactWitnessDeligneComplex)

/-- The ordinary regular class read from the full ambient support
uses its oriented local coefficient line. -/
def compactAmbientSupportRegularBetti :
    B.obj compactCubicAdditiveSupportModel ⟶ UQ.obj (Basic.singularCohomology (ModuleCat.of ℚ ℚ) S 4) :=
  B.map compactAmbientSupportToRegularRational ≫ (scalarIso M).hom ≫ (UQ.mapIso regularRationalReadout).hom

private theorem rationalReadout_regular :
    (J A 6).map a ≫ regularRationalReadout.hom =
      (readout compactWitnessDeligneComplex).hom ≫ compactWitnessIH4ToRegularBetti := by
  let b : (t.truncLE 5).obj M ≅ D := rationalOpenSupportDeligneIso
  let e : M ≅ (derivedRationalPushforward f).obj ((directImageConstant j)⟦(-2 : ℤ)⟧) :=
    rationalFullSupportIsoOfRegularSquare i k j f regularCubicInclusion_isClosedEmbedding regularCubicInclusion_square
  let F := J A 6
  have h : F.map ((t.truncLEι 5).app M) ≫ F.map e.hom ≫
      (readout (directImageConstant j)).hom ≫ (hypercohomology_pushforwardIso j 4 (constantRationalComplex S)).hom =
      F.map b.hom ≫ (readout compactWitnessDeligneComplex).hom ≫ (J Z 4).map s ≫
        (hypercohomology_pushforwardIso j 4 (constantRationalComplex S)).hom :=
    rationalDeligneRegularRestriction_global i k j f regularCubicInclusion_isClosedEmbedding
      regularCubicInclusion_square compactWitnessRegularInclusion_isOpenEmbedding witnessInclusion_isClosedEmbedding
  have hC : compactWitnessIH4ToRegularBetti = (J Z 4).map s ≫ absolute.hom := by
    change firstStepToBetti j I 4 compactWitnessPoint0 = _
    rw [firstStepToBetti_eq_canonical]
    exact (Category.assoc _ _ _).symm
  let c := (readout (directImageConstant j)).hom
  let d := (hypercohomology_pushforwardIso j 4 (constantRationalComplex S)).hom
  let v := (totalBettiSheafIso j I 4).inv
  let u := (readout compactWitnessDeligneComplex).hom
  let s₀ := (J Z 4).map s
  change F.map (b.inv ≫ (t.truncLEι 5).app M) ≫ (F.map e.hom ≫ c ≫ d ≫ v) = _
  rw [F.map_comp,hC]
  change (F.map b.inv ≫ F.map ((t.truncLEι 5).app M)) ≫ (F.map e.hom ≫ c ≫ d ≫ v) = u ≫ s₀ ≫ d ≫ v
  have h' := congrArg (fun z => F.map b.inv ≫ z ≫ v) h
  have hb : F.map b.inv ≫ F.map b.hom = 𝟙 _ := by rw [← F.map_comp,b.inv_hom_id,F.map_id]
  simpa only [Category.assoc,reassoc_of% hb,Category.id_comp] using h'

/-- On the exact geometric supported resolution, restriction and the
ordinary Betti map of the oriented intersection class agree. -/
theorem compactOrientedSupportIH4Iso_regular :
    B.map ((tAb.truncLEι 5).app compactCubicAdditiveSupportModel) ≫ compactAmbientSupportRegularBetti =
      compactOrientedSupportIH4Iso.hom ≫ UQ.map compactWitnessIH4ToRegularBetti := by
  let e := compactCubicOrientedAdditiveDeligneIso
  let c := (scalarIso M).hom
  let β := (scalarIso D).hom
  let q := regularRationalReadout.hom
  let u := (readout compactWitnessDeligneComplex).hom
  let r : (J Z 4).obj compactWitnessDeligneComplex ⟶ Basic.singularCohomology (ModuleCat.of ℚ ℚ) S 4 :=
    compactWitnessIH4ToRegularBetti
  change B.map ((tAb.truncLEι 5).app compactCubicAdditiveSupportModel) ≫
    (B.map compactAmbientSupportToRegularRational ≫ c ≫ UQ.map q) =
    (B.map e.hom ≫ β ≫ UQ.map u) ≫ UQ.map r
  have he : (tAb.truncLEι 5).app compactCubicAdditiveSupportModel ≫ compactAmbientSupportToRegularRational =
      e.hom ≫ P.map a := compactCubicOrientedAdditiveDeligneIso_regular.symm
  have hc : B.map (P.map a) ≫ c = β ≫ UQ.map ((J A 6).map a) := scalarIso_naturality a
  have hq : (J A 6).map a ≫ q = u ≫ r := rationalReadout_regular
  simp only [Category.assoc]
  rw [← B.map_comp_assoc,he,B.map_comp_assoc]
  calc
    _ = B.map e.hom ≫ (B.map (P.map a) ≫ c) ≫ UQ.map q := by simp only [Category.assoc]
    _ = B.map e.hom ≫ β ≫ UQ.map ((J A 6).map a ≫ q) := by rw [hc,UQ.map_comp]; simp only [Category.assoc]
    _ = _ := by rw [hq,UQ.map_comp]

/-- The oriented support readout as a map to actual rational singular
cohomology of the ambient pair. -/
def compactOrientedAmbientRelative : compactWitnessIH4 →ₗ[ℚ]
    relativeSingularCohomology (ModuleCat.of ℚ ℚ) A (ambientComplement : Set A) 6 :=
  AddMonoidHom.toRatLinearMap (show compactWitnessIH4 →+
      relativeSingularCohomology (ModuleCat.of ℚ ℚ) A (ambientComplement : Set A) 6 from
    (compactOrientedSupportIH4Iso.inv ≫ B.map ((tAb.truncLEι 5).app compactCubicAdditiveSupportModel) ≫
      (compactRelativeBettiToDerivedSupportIso 6).inv).hom)

/-- In degree six the oriented relative class restricts to the original
degree-four Betti class after removing its normal direction. -/
theorem compactOrientedAmbientRelative_regular (x : compactWitnessIH4) :
    compactAmbientSupportRegularBetti ((compactRelativeBettiToDerivedSupportIso 6).hom
      (compactOrientedAmbientRelative x)) = compactWitnessIH4ToRegularBetti x := by
  let e := compactOrientedSupportIH4Iso
  let b := compactRelativeBettiToDerivedSupportIso 6
  let a := B.map ((tAb.truncLEι 5).app compactCubicAdditiveSupportModel)
  have h := ConcreteCategory.congr_hom compactOrientedSupportIH4Iso_regular (e.inv x)
  change compactAmbientSupportRegularBetti (a (e.inv x)) = compactWitnessIH4ToRegularBetti (e.hom (e.inv x)) at h
  change compactAmbientSupportRegularBetti (b.hom (b.inv (a (e.inv x)))) = _
  rw [Iso.inv_hom_id_apply] at h
  rw [Iso.inv_hom_id_apply]
  exact h

local instance : T2Space A := compactAmbient_t2Space
local instance (V : Opens A) : ParacompactSpace V := compactAmbient_open_paracompact V

private abbrev O := ambientComplement
private abbrev V := ambientRegularOpen
private abbrev LocalRelative := relativeCohomologyPresheaf (ModuleCat.of ℚ ℚ) A (O : Set A) 6

/-- Ordinary regular residue in the positive rational normal orientation.
Its relative domain consists of sections on the actual punctured ambient. -/
def compactRegularRationalResidueComparison : UQ.obj (LocalRelative.obj (op (⊤ ⊓ V))) ≅
    UQ.obj (Basic.singularCohomology (ModuleCat.of ℚ ℚ) S 4) :=
  relativeBettiToRestrictedDerivedSupportIso A ambientComplement_le_regularOpen compactAmbient_contractibleOpenBasis 6 ≪≫
    B.mapIso compactRegularSupportModelRationalIso ≪≫ scalarIso M ≪≫ UQ.mapIso regularRationalReadout

/-- Restriction of the ordinary rational relative class to the punctured ambient. -/
abbrev compactRelativeRationalRegularRestriction :=
  (relativeCohomologyPresheafTopIso (ModuleCat.of ℚ ℚ) A (O : Set A) 6).inv ≫
  LocalRelative.map (Opens.infLELeft ⊤ V).op

private theorem compactRationalResidue_restrict :
    (compactRelativeBettiToDerivedSupportIso 6).hom ≫ compactAmbientSupportRegularBetti =
      UQ.map compactRelativeRationalRegularRestriction ≫ compactRegularRationalResidueComparison.hom := by
  let b := compactRelativeBettiToDerivedSupportIso 6
  let r := compactRegularRationalResidueComparison.hom
  let m := B.map compactAmbientSupportRegularRestriction
  let w := relativeBettiToRestrictedDerivedSupportIso A ambientComplement_le_regularOpen compactAmbient_contractibleOpenBasis 6
  let z := B.map compactRegularSupportModelRationalIso.hom ≫ (scalarIso M).hom ≫ (UQ.mapIso regularRationalReadout).hom
  let p := compactRelativeRationalRegularRestriction
  have h₀ : b.hom ≫ m = UQ.map p ≫ w.hom :=
    relativeBettiToRestrictedDerivedSupportIso_restrict A ambientComplement_le_regularOpen compactAmbient_contractibleOpenBasis 6
  have h₁ : compactAmbientSupportRegularBetti = m ≫ z := by
    unfold compactAmbientSupportRegularBetti
    rw [compactAmbientSupportToRegularRational_factor,B.map_comp,Category.assoc]
  have h₂ : w.hom ≫ z = r := rfl
  calc
    _ = (b.hom ≫ m) ≫ z := (congrArg (b.hom ≫ ·) h₁).trans (Category.assoc _ _ _).symm
    _ = (UQ.map p ≫ w.hom) ≫ z := congrArg (· ≫ z) h₀
    _ = UQ.map p ≫ r := (Category.assoc _ _ _).trans (congrArg (UQ.map p ≫ ·) h₂)

/-- Under the relative-cochain restriction, the oriented class has
the ordinary regular Betti class as its rational residue. -/
theorem compactRegularRationalResidueComparison_oriented (x : compactWitnessIH4) :
    compactRegularRationalResidueComparison.hom (compactRelativeRationalRegularRestriction (compactOrientedAmbientRelative x)) =
      compactWitnessIH4ToRegularBetti x := by
  let b := compactRelativeBettiToDerivedSupportIso 6
  let r := compactRegularRationalResidueComparison.hom
  let p := UQ.map compactRelativeRationalRegularRestriction
  let c := compactAmbientSupportRegularBetti
  let y := compactOrientedAmbientRelative x
  have hh : b.hom ≫ c = p ≫ r := compactRationalResidue_restrict
  have hx : compactAmbientSupportRegularBetti (b.hom (compactOrientedAmbientRelative x)) =
      r (compactRelativeRationalRegularRestriction (compactOrientedAmbientRelative x)) := by
    have h := congrArg (fun f :
      UQ.obj (relativeSingularCohomology (ModuleCat.of ℚ ℚ) A (ambientComplement : Set A) 6) ⟶
        UQ.obj (Basic.singularCohomology (ModuleCat.of ℚ ℚ) S 4) => f.hom y) hh
    change c (b.hom y) = r (p y) at h
    exact h
  exact hx.symm.trans (compactOrientedAmbientRelative_regular x)

#print axioms compactOrientedSupportIH4Iso_regular
#print axioms compactOrientedAmbientRelative_regular
#print axioms compactRegularRationalResidueComparison_oriented

private abbrev ΓW := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor W
private abbrev UW := rationalSheafForget W
local instance orientedRegularAdditiveDerived : HasDerivedCategory (W.Sheaf Ab) := HasDerivedCategory.standard _
local instance orientedRegularAdditivePush : (TopCat.Sheaf.pushforward Ab k).Additive := ⟨by intros; rfl⟩
local instance orientedRegularGammaAdd : ΓW.Additive := ⟨by intros; rfl⟩
local instance orientedRegularForgetAdd : UW.Additive := rationalSheafForgetAdditive W

private abbrev BW := ΓW.rightDerivedFunctorPlus ⋙ H
private abbrev Rk := (TopCat.Sheaf.pushforward Ab k).rightDerivedFunctorPlus
private abbrev T₀ := DerivedCategory.Plus.singleFunctor (W.Sheaf Ab) 2
private abbrev K := (rationalSheafPushforward i).obj (constantRationalSheaf S)
private abbrev e₀ := rightDerivedSingleTransport UW (Iso.refl (UW.obj K)) 2
private abbrev e₁ := (rationalSheafForgetDerivedPushforwardIso k).app T

/-- The final reading of the rational normal line, on its own smooth
divisor rather than on the punctured ambient space. -/
def compactNormalLineBettiReadout : (BW.obj (T₀.obj (UW.obj K))) ≅
    UQ.obj (Basic.singularCohomology (ModuleCat.of ℚ ℚ) S 4) :=
  BW.mapIso e₀.symm ≪≫ rationalAdditiveGlobalCohomology W 6 T ≪≫
    UQ.mapIso (rationalRegularDivisorCohomologyIso i regularCubicInclusion_isClosedEmbedding ≪≫
      (totalBettiSheafIso j I 4).symm)

theorem compactRegularRationalResidueComparison_open :
    let u := relativeBettiToRestrictedDerivedSupportIso A ambientComplement_le_regularOpen
      compactAmbient_contractibleOpenBasis 6
    let e := compactRegularOrientedSingleIso
    let p := (additiveDerivedSections_pushforwardIso k).hom.app compactRegularSupportedDerived
    compactRegularRationalResidueComparison.hom =
      u.hom ≫ H.map p ≫ BW.map e.hom ≫ compactNormalLineBettiReadout.hom := by
  intro u e p
  let v := rationalRegularDivisorCohomologyIso i regularCubicInclusion_isClosedEmbedding
  let Z₀ := (totalBettiSheafIso j I 4).symm
  let a := (hypercohomology_pushforwardIso k 6 T).hom
  let θ := (additiveDerivedSections_pushforwardIso k).hom
  have hr : regularRationalReadout.hom = a ≫ v.hom ≫ Z₀.hom := by
    have h := rationalFullSupportIsoOfRegularSquare_factor i k j f
      regularCubicInclusion_isClosedEmbedding regularCubicInclusion_square
    exact (by
      change (J A 6).map _ ≫ (readout (directImageConstant j)).hom ≫
        (hypercohomology_pushforwardIso j 4 (constantRationalComplex S)).hom = _ at h
      simpa only [regularRationalReadout,absolute,Iso.trans_hom,Functor.mapIso_hom,Category.assoc] using
        congrArg (· ≫ Z₀.hom) h)
  have hs : B.map e₁.inv ≫ (scalarIso M).hom ≫ UQ.map a =
      H.map (θ.app (UW.rightDerivedFunctorPlus.obj T)) ≫ (rationalAdditiveGlobalCohomology W 6 T).hom :=
    rationalAdditivePushforwardCohomology k 6 T
  have hn : B.map (Rk.map (e.hom ≫ e₀.inv)) ≫ H.map (θ.app (UW.rightDerivedFunctorPlus.obj T)) =
      H.map p ≫ BW.map (e.hom ≫ e₀.inv) := by
    let c := e.hom ≫ e₀.inv
    change H.map (G.map (Rk.map c)) ≫ H.map (θ.app _) =
      H.map (θ.app _) ≫ H.map (ΓW.rightDerivedFunctorPlus.map c)
    rw [← H.map_comp,← H.map_comp]
    exact congrArg H.map (θ.naturality c)
  change u.hom ≫ B.map (Rk.map (e.hom ≫ e₀.inv) ≫ e₁.inv) ≫ (scalarIso M).hom ≫
      UQ.map regularRationalReadout.hom = _
  rw [hr]
  simp only [UQ.map_comp,B.map_comp,Category.assoc]
  change u.hom ≫ H.map (G.map (Rk.map (e.hom ≫ e₀.inv))) ≫ H.map (G.map e₁.inv) ≫
      (scalarIso M).hom ≫ UQ.map a ≫ UQ.map v.hom ≫ UQ.map Z₀.hom = _
  rw [reassoc_of% hs,reassoc_of% hn]
  simp only [compactNormalLineBettiReadout,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,Functor.map_comp,Category.assoc]
  rfl

#print axioms compactRegularRationalResidueComparison_open

end
end MumfordUpstream.CubicOrientedDeligneComparison
