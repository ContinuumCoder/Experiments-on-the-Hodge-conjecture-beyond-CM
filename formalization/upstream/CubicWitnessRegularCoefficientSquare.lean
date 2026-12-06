import MumfordUpstream.CubicWitnessRationalRegularTransport
import MumfordUpstream.CubicWitnessRegularAdditiveOrientation
import MumfordUpstream.CubicWitnessRegularThomGerms
import MumfordUpstream.RationalComplexInjectiveSupport
import MumfordUpstream.RationalOpenCochainComparison
import MumfordUpstream.SupportCoefficientScalarComparison
import MumfordUpstream.ClosedLocallyConstantBettiReadout
import MumfordUpstream.ClosedGlobalTopNaturality
import MumfordUpstream.AdditiveRationalAbsoluteHomeomorphism
import Mumford.ThomOpenBases

/-! The coefficient change on the actual regular pair is multiplication
by a single nonzero scalar relative to the two geometric orientations. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves MumfordUpstream.RelativeSheafRationalComplex
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAmbientSeparation
open MumfordUpstream.SupportedInjectiveCohomologyDeck
open CubicProjectiveTopology CubicRegularAmbient Mumford.ThomOpenBases
open MumfordUpstream.ClosedLocallyConstantBettiReadout
open MumfordUpstream.ClosedGlobalTopNaturality MumfordUpstream.LocallyConstantAbsoluteTarget
open MumfordUpstream.AdditiveRationalAbsoluteHomeomorphism CubicIntrinsicIHRelativeDeck
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.PositiveCohomologyConjugation.CM.Construction
open OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RationalComplex
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Sheaf
open OAI.AlgebraicTopology.Support

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev Y := schemeComplexPointsFunctor.obj witnessRegularAmbientOver
private abbrev D := schemeComplexPointsFunctor.obj witnessOriginalRegularOver
private abbrev A := Y.Sheaf Ab
private abbrev i : D ⟶ Y := schemeComplexPointsFunctor.map witnessRegularDivisorInclusion
private abbrev T := witnessRegularLocalizationOpen
private abbrev P := TopCat.Sheaf.pushforward Ab i

open CubicAlgebraicAmbient in
local instance witnessCoefficientAmbientIntegral : IsIntegral compactAmbientSchemeOver.left :=
  cubicAmbientScheme_isIntegral
local instance witnessCoefficientAmbientNonempty : Nonempty witnessRegularAmbientOver.left :=
  Nonempty.map witnessRegularDivisorInclusion.left (inferInstance : Nonempty witnessOriginalRegularOver.left)
local instance witnessCoefficientRegularIntegral : IsIntegral witnessRegularAmbientOver.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance witnessCoefficientMetrizable : MetrizableSpace Y := by
  let : MetrizableSpace CompactAmbient := CubicAmbientSeparation.compactAmbient_metrizableSpace
  exact witnessRegularAmbientPointHomeomorph.symm.isEmbedding.metrizableSpace
local instance witnessCoefficientPara (U : Opens Y) : ParacompactSpace U := by
  let : MetricSpace Y := metrizableSpaceMetric Y
  infer_instance
local instance witnessCoefficientLocallyContractible : StronglyLocallyContractibleSpace Y :=
  stronglyLocallyContractibleSpace_of_chartedSpace (RegularSmoothness.NativeModel witnessRegularAmbientOver)
    (schemeComplexPoints witnessRegularAmbientOver)
local instance witnessCoefficientConnected : PathConnectedSpace D :=
  letI : PathConnectedSpace compactWitnessRegularOpen := cubicRegularTop_pathConnected
  witnessOriginalRegularPointHomeomorph.pathConnectedSpace
local instance witnessCoefficientDerived : HasDerivedCategory A := HasDerivedCategory.standard _
local instance witnessCoefficientDivisorDerived : HasDerivedCategory (D.Sheaf Ab) := HasDerivedCategory.standard _

private abbrev S := DerivedCategory.Plus.singleFunctor A 2
private theorem h : ContractibleNeighborhoodBasis Y :=
  charted_contractibleOpenBasis (X := TopCat.of (schemeComplexPoints witnessRegularAmbientOver))
    (E := RegularSmoothness.NativeModel witnessRegularAmbientOver)
private abbrev g := rationalComplexInjectiveSupportChange Y T h
private abbrev b := witnessRegularComplexThomLocallyConstantOrientation
private abbrev qToLC := (rationalSheafForget D).mapIso (Mumford.RationalOpenCochainComparison.constantQIso D)

/-- The rational orientation on the scheme-point pair in the same
locally constant coefficient convention as the complex orientation. -/
def witnessRationalRegularLocallyConstantOrientation :=
  S.mapIso (P.mapIso qToLC).symm ≪≫ witnessRationalRegularOrientation

private theorem coefficientChange_nonzero : g ≠ 0 := by
  let e := relativeCohomologyPresheafTopIso Q Y (T : Set Y) 2
  let u := witnessRegularThomTopSection
  have hu : u ≠ 0 := by
    intro hz
    let y : D := Classical.choice (inferInstance : Nonempty D)
    have hy := witnessRegularThomTopSection_nonzero_germ y
    let p := (relativeCohomologyPresheaf Q Y (T : Set Y) 2).germ ⊤ (i y) (by trivial)
    exact hy ((congrArg p hz).trans p.hom.map_zero)
  exact rationalComplexInjectiveSupportChange_ne_zero Y T h 2 u hu

/-- The genuine change of cochains is complexification of the rational
normal line followed by a fixed nonzero complex scalar. -/
theorem witnessRegularCoefficientSquare :
    ∃ a : ℂ, a ≠ 0 ∧ witnessRationalRegularLocallyConstantOrientation.hom ≫ g =
      S.map (closedLocallyConstantCoefficientScalar i a) ≫ b.hom := by
  let hi := schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion witnessRegularDivisorInclusion
  exact supportCoefficientScalarComparison i hi.isEmbedding.isInducing 2
    witnessRationalRegularLocallyConstantOrientation b g coefficientChange_nonzero

#print axioms witnessRegularCoefficientSquare

local instance witnessCoefficientDivisorMetrizable : MetrizableSpace D := by
  let : MetrizableSpace CompactAmbient := CubicAmbientSeparation.compactAmbient_metrizableSpace
  let : MetrizableSpace CompactWitness := witnessInclusion_isClosedEmbedding.isEmbedding.metrizableSpace
  let : MetrizableSpace CubicRegularAmbient.cubicRegularTop :=
    inferInstanceAs (MetrizableSpace compactWitnessRegularOpen)
  exact witnessOriginalRegularPointHomeomorph.symm.isEmbedding.metrizableSpace
local instance witnessCoefficientDivisorLocallyPath : LocallyPathConnectedSpace D :=
  locallyPathConnectedSpace_of_chartedSpace (RegularSmoothness.NativeModel witnessOriginalRegularOver)
    (schemeComplexPoints witnessOriginalRegularOver)
local instance witnessCoefficientDivisorLocallyContractible : StronglyLocallyContractibleSpace D :=
  stronglyLocallyContractibleSpace_of_chartedSpace (RegularSmoothness.NativeModel witnessOriginalRegularOver)
    (schemeComplexPoints witnessOriginalRegularOver)
local instance witnessCoefficientAbDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
private abbrev Γ := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y
local instance witnessCoefficientGammaAdditive : Γ.Additive := ⟨by intros; rfl⟩
private abbrev B := Γ.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor Ab 6
private abbrev iClosed : Topology.IsClosedEmbedding i :=
  schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion witnessRegularDivisorInclusion
private abbrev betaQ := closedRationalLocallyConstantBetti i iClosed 2 4
private abbrev betaC := closedComplexLocallyConstantBetti i iClosed 2 4
private abbrev UQ : ModuleCat.{0} ℚ ⥤ Ab := forget₂ _ _
private abbrev UC : ModuleCat.{0} ℂ ⥤ Ab := forget₂ _ _
private abbrev c := ModuleCat.of ℂ ℂ
private abbrev Dt := TopCat.of (⊤ : Opens D)

/-- The same scalar appears on every ordinary Betti class of the actual
smooth divisor. -/
theorem witnessRegularCoefficient_onBetti :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ x : Basic.singularCohomology Q Dt 4,
      B.map g (B.map witnessRationalRegularLocallyConstantOrientation.hom (betaQ.hom x)) =
        B.map b.hom (betaC.hom (a • rationalToComplexCohomology Dt 4 x)) := by
  obtain ⟨a,ha,h⟩ := witnessRegularCoefficientSquare
  let p := witnessRationalRegularLocallyConstantOrientation.hom
  let t := closedLocallyConstantCoefficientScalar i a
  let r := rationalToComplexCohomology Dt 4
  let m := UC.map (a • 𝟙 (Basic.singularCohomology c Dt 4))
  have h₁ : B.map p ≫ B.map g = B.map (S.map t) ≫ B.map b.hom := by
    rw [← B.map_comp,← B.map_comp,h]
  have h₂ : betaQ.hom ≫ B.map (S.map t) = UQ.map r ≫ m ≫ betaC.hom :=
    closedLocallyConstantBetti_coefficient_scalar i iClosed 2 4 a
  refine ⟨a,ha,fun x => ?_⟩
  have hx := congrArg (fun f => f.hom (betaQ.hom x)) h₁
  have hy := congrArg (fun f => f.hom x) h₂
  exact hx.trans (congrArg (B.map b.hom) hy)

#print axioms witnessRegularCoefficient_onBetti

private abbrev Yt := TopCat.of (⊤ : Opens Y)
private abbrev V := relativeOpenSubspace (T : Set Y) (⊤ : Opens Y)
private abbrev betaR := rationalRelativeBettiToInjective Y T h 6
private abbrev betaZ := complexRelativeBettiToInjective Y T 6

/-- A complex orientation with the specified normalization on the
closed line carries the rational relative classes up to the same scalar. -/
theorem witnessRegularThom_normalizedRationalClasses
    (L : Basic.singularCohomology c Dt 4 →ₗ[ℂ] relativeSingularCohomology c Yt V 6)
    (hL : ∀ x, B.map b.hom (betaC.hom x) = betaZ.hom (L x)) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀
      (x : Basic.singularCohomology Q Dt 4) (y : relativeSingularCohomology Q Yt V 6),
      B.map witnessRationalRegularLocallyConstantOrientation.hom (betaQ.hom x) = betaR.hom y →
      L (rationalToComplexCohomology Dt 4 x) = a • rationalToComplexRelativeCohomology Yt V 6 y := by
  obtain ⟨a,ha,hA⟩ := witnessRegularCoefficient_onBetti
  refine ⟨a⁻¹,inv_ne_zero ha,fun x y hxy => ?_⟩
  let q := rationalToComplexCohomology Dt 4 x
  let z := rationalToComplexRelativeCohomology Yt V 6 y
  have hc : B.map g (betaR.hom y) = betaZ.hom z := by
    have hh := rationalComplexInjectiveSupportChange_Betti Y T h 6
    exact congrArg (fun m :
      UQ.obj (relativeSingularCohomology Q Yt V 6) ⟶
        B.obj (DerivedCategory.Plus.Q.obj (ComplexSupportInjective.relativeSupportComplex Y T)) => m.hom y) hh
  have h₀ : B.map g (B.map witnessRationalRegularLocallyConstantOrientation.hom (betaQ.hom x)) =
      betaZ.hom (L (a • q)) := (hA x).trans (hL (a • q))
  have h₁ : betaZ.hom (L (a • q)) = betaZ.hom z := h₀.symm.trans ((congrArg (B.map g) hxy).trans hc)
  have h₂ : L (a • q) = z := (AddCommGrpCat.mono_iff_injective betaZ.hom).mp inferInstance h₁
  rw [map_smul] at h₂
  calc
    L q = a⁻¹ • (a • L q) := by rw [smul_smul,inv_mul_cancel₀ ha,one_smul]
    _ = a⁻¹ • z := congrArg (a⁻¹ • ·) h₂

#print axioms witnessRegularThom_normalizedRationalClasses

private abbrev W := ambientRegularTop
private abbrev O := (ambientComplement : Set ambientTop)
private abbrev Wopen := ambientRegularOpen.inclusion' ⁻¹' O
private abbrev d : D ⟶ TopCat.of compactWitnessRegularOpen :=
  (TopCat.isoOfHomeo (X := TopCat.of compactWitnessRegularOpen) (Y := D) witnessOriginalRegularPointHomeomorph).inv
private abbrev rW := relativeSingularCohomologyMap Q ambientRegularOpen.inclusion'
  (A := Wopen) (B := O) (fun _ hz => hz) 6
private abbrev gt := (DerivedCategory.Plus.homologyFunctor Ab 4).map
  ((derivedGlobalTopIso D).hom.app
    ((DerivedCategory.Plus.singleFunctor (D.Sheaf Ab) 0).obj ((rationalSheafForget D).obj (constantRationalSheaf D))))
private abbrev tl := Functor.singularCohomologyPullback Q (Opens.inclusionTopIso D).hom 4

/-- The two ordinary realizations of the rational constant sheaf on
the smooth divisor read the same Betti class. -/
def WitnessRegularRationalOrdinaryReadout : Prop :=
  (rationalAbsoluteTargetIso D 4).hom =
    gt ≫ (additiveRationalAbsoluteBetti D 4).hom ≫ UQ.map tl ≫
      (rationalBettiToLocallyConstant D 4).hom

/-- The ordinary complex residue uses the relative cochains of the
normal pair and its complexified Thom orientation. -/
def WitnessRegularComplexResidueReadout
    (L : Basic.singularCohomology c Dt 4 →ₗ[ℂ] relativeSingularCohomology c Yt V 6) : Prop :=
  ∀ x, B.map b.hom (betaC.hom x) = betaZ.hom (L x)

/-- The ordinary complex residue in the original topological pair,
normalized on the compact rational intersection-cohomology classes. -/
theorem witnessRegularCubicThom_normalization
    (L : Basic.singularCohomology c Dt 4 →ₗ[ℂ] relativeSingularCohomology c Yt V 6)
    (hAbs : WitnessRegularRationalOrdinaryReadout) (hL : WitnessRegularComplexResidueReadout L) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ x : compactWitnessIH4,
      witnessRegularResidueFromTop L (rationalToComplexCohomology D 4
        (Functor.singularCohomologyPullback Q d 4 (compactWitnessIH4ToRegularBetti x))) =
      a • rationalToComplexRelativeCohomology W Wopen 6
        (rW ((compactIntrinsicIH4RelativeGermKernelEquiv x).val)) := by
  obtain ⟨a,ha,h⟩ := witnessRegularThom_normalizedRationalClasses L hL
  have hX (x : compactWitnessIH4) :
      L (rationalToComplexCohomology Dt 4 (witnessRegularRationalOrdinaryClass x)) =
        a • rationalToComplexRelativeCohomology Yt V 6 (witnessRegularRationalRelativeClass x) :=
    h (witnessRegularRationalOrdinaryClass x) (witnessRegularRationalRelativeClass x)
      (witnessRegularRationalLineClass_locallyConstant hAbs x)
  exact witnessRegularResidueFromTop_normalized L a ha hX

#print axioms witnessRegularCubicThom_normalization

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
