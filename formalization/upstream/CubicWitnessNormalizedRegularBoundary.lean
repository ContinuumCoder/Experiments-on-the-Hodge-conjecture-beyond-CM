import MumfordUpstream.CubicWitnessRegularCoefficientSquare
import MumfordUpstream.CubicWitnessFilteredRegularBoundaryAssembly
import MumfordUpstream.RegularOrientationBettiTargetNormalization

/-! The normalized smooth residue gives the regular pole boundary of the
actual compact intersection class. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.CubicPlaneConfiguration MumfordUpstream.CubicAmbientTopology
open MumfordUpstream.CubicRegularAmbient MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicIntrinsicIHRelativeDeck MumfordUpstream.CubicAmbientSeparation
open MumfordUpstream.CubicAlgebraicAmbient
open MumfordUpstream.ComplexRegularSupportLine MumfordUpstream.ClosedLocallyConstantBettiReadout
open MumfordUpstream.RelativeSheafRationalComplex
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev W := ambientRegularTop
private abbrev U := ambientRegularOpen.inclusion' ⁻¹' (ambientComplement : Set ambientTop)
private abbrev Y := schemeComplexPointsFunctor.obj witnessRegularAmbientOver
private abbrev D := schemeComplexPointsFunctor.obj witnessOriginalRegularOver
private abbrev Ytop := TopCat.of (⊤ : Opens Y)
private abbrev Dtop := TopCat.of (⊤ : Opens D)
private abbrev V := relativeOpenSubspace (witnessRegularLocalizationOpen : Set Y) (⊤ : Opens Y)
private abbrev e : TopCat.of (schemeComplexPoints witnessOriginalComplementOver) ≅ TopCat.of (↥U) :=
  TopCat.isoOfHomeo witnessOriginalRegularTopologicalComplement

private abbrev Ab := AddCommGrpCat.{0}
private abbrev UC : ModuleCat.{0} ℂ ⥤ Ab := forget₂ _ _
private abbrev i := schemeComplexPointsFunctor.map witnessRegularDivisorInclusion
private abbrev O := witnessRegularLocalizationOpen
private abbrev Γ := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y
local instance witnessNormalizedGammaAdd : Γ.Additive := ⟨by intros; rfl⟩
local instance witnessNormalizedGroupDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance witnessNormalizedAmbientDerived : HasDerivedCategory (Y.Sheaf Ab) := HasDerivedCategory.standard _
local instance witnessNormalizedCompactIntegral : IsIntegral compactAmbientSchemeOver.left :=
  cubicAmbientScheme_isIntegral
local instance witnessNormalizedAmbientNonempty : Nonempty witnessRegularAmbientOver.left :=
  Nonempty.map witnessRegularDivisorInclusion.left (inferInstance : Nonempty witnessOriginalRegularOver.left)
local instance witnessNormalizedAmbientIntegral : IsIntegral witnessRegularAmbientOver.left :=
  isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance witnessNormalizedAmbientMetric : MetrizableSpace Y := by
  let : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace
  exact witnessRegularAmbientPointHomeomorph.symm.isEmbedding.metrizableSpace
local instance witnessNormalizedDivisorMetric : MetrizableSpace D := by
  let : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace
  let : MetrizableSpace CompactWitness := witnessInclusion_isClosedEmbedding.isEmbedding.metrizableSpace
  let : MetrizableSpace CubicRegularAmbient.cubicRegularTop :=
    inferInstanceAs (MetrizableSpace compactWitnessRegularOpen)
  exact witnessOriginalRegularPointHomeomorph.symm.isEmbedding.metrizableSpace
local instance witnessNormalizedAmbientContractible : StronglyLocallyContractibleSpace Y :=
  stronglyLocallyContractibleSpace_of_chartedSpace (RegularSmoothness.NativeModel witnessRegularAmbientOver)
    (schemeComplexPoints witnessRegularAmbientOver)
local instance witnessNormalizedDivisorContractible : StronglyLocallyContractibleSpace D :=
  stronglyLocallyContractibleSpace_of_chartedSpace (RegularSmoothness.NativeModel witnessOriginalRegularOver)
    (schemeComplexPoints witnessOriginalRegularOver)
local instance witnessNormalizedDivisorPath : LocallyPathConnectedSpace D :=
  locallyPathConnectedSpace_of_chartedSpace (RegularSmoothness.NativeModel witnessOriginalRegularOver)
    (schemeComplexPoints witnessOriginalRegularOver)

private abbrev B := Γ.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor Ab 6
private abbrev S := DerivedCategory.Plus.singleFunctor (Y.Sheaf Ab) 2
private abbrev iClosed : Topology.IsClosedEmbedding i :=
  schemeComplexPoints.isClosedEmbedding_map_of_isClosedImmersion witnessRegularDivisorInclusion
private abbrev beta := closedComplexLocallyConstantBetti i iClosed 2 4
private abbrev absSrc := absoluteBettiToAdditiveNormalSource i iClosed
private abbrev eLC := S.mapIso
  (((TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) i) ⋙ sheafForget Y).mapIso
    (OAI.Analysis.DifferentialForms.Manifold.DeRhamResolution.constantComplexLocallyConstantIsoOn D))
private abbrev t := Opens.inclusionTopIso D

/-- The closed degree-six source uses the literal ordinary complex
Betti class on the divisor, with its locally constant coefficient line. -/
def WitnessRegularComplexOrdinaryReadout : Prop :=
  UC.map (Functor.singularCohomologyPullback C t.hom 4) ≫ beta.hom =
    absSrc.hom ≫ B.map eLC.hom

private abbrev rawThom :=
  complexRegularOrientationToRelativeGlobal i iClosed O rfl exists_witnessRegularNormalPair
    witnessRegularComplexThomTopSection witnessRegularComplexThomTopSection_nonzero_germ 4

/-- The Thom map of the actual regular pair evaluated on the top
open of the smooth divisor. -/
def witnessRegularComplexThomBetti :
    Basic.singularCohomology C Dtop 4 →ₗ[ℂ] relativeSingularCohomology C Ytop V 6 :=
  rawThom.hom.hom.comp (Functor.singularCohomologyPullback C t.inv 4).hom

theorem witnessRegularComplexThomBetti_top (x : Basic.singularCohomology C D 4) :
    witnessRegularComplexThomBetti (Functor.singularCohomologyPullback C t.hom 4 x) =
      rawThom.hom x := by
  have h : Functor.singularCohomologyPullback C t.hom 4 ≫
      Functor.singularCohomologyPullback C t.inv 4 = 𝟙 _ := by
    rw [← Functor.singularCohomologyPullback_comp,t.inv_hom_id,Functor.singularCohomologyPullback_id]
  exact congrArg rawThom.hom (ConcreteCategory.congr_hom h x)

theorem witnessRegularComplexResidueReadout_of_ordinary
    (h : WitnessRegularComplexOrdinaryReadout) :
    WitnessRegularComplexResidueReadout witnessRegularComplexThomBetti := by
  intro x
  let a := Functor.singularCohomologyPullback C t.inv 4 x
  have hx : Functor.singularCohomologyPullback C t.hom 4 a = x := by
    have hp : Functor.singularCohomologyPullback C t.inv 4 ≫
        Functor.singularCohomologyPullback C t.hom 4 = 𝟙 _ := by
      rw [← Functor.singularCohomologyPullback_comp,t.hom_inv_id,Functor.singularCohomologyPullback_id]
    exact ConcreteCategory.congr_hom hp x
  have hA : beta.hom x = B.map eLC.hom (absSrc.hom a) := by
    have h₀ := ConcreteCategory.congr_hom h a
    change beta.hom (Functor.singularCohomologyPullback C t.hom 4 a) =
      B.map eLC.hom (absSrc.hom a) at h₀
    exact (congrArg beta.hom hx).symm.trans h₀
  have hB := regularComplexAdditiveUnshiftedOrientation_betti i iClosed O rfl exists_witnessRegularNormalPair
    witnessRegularComplexThomTopSection witnessRegularComplexThomTopSection_nonzero_germ a
  have hh := relativeBettiToAdditiveNormalTarget_eq Y O
  rw [hh] at hB
  let b := witnessRegularComplexThomAdditiveOrientation
  let bc := witnessRegularComplexThomLocallyConstantOrientation
  change B.map bc.hom (beta.hom x) = _
  rw [hA]
  have he : eLC.hom ≫ bc.hom = b.hom := by
    change eLC.hom ≫ eLC.inv ≫ b.hom = b.hom
    exact eLC.hom_inv_id_assoc _
  have he' := ConcreteCategory.congr_hom ((B.map_comp eLC.hom bc.hom).symm.trans (congrArg B.map he)) (absSrc.hom a)
  exact he'.trans hB.symm

#print axioms witnessRegularComplexResidueReadout_of_ordinary
#print axioms witnessRegularComplexThomBetti_top

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (P : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hP : ∀ j i, (P j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet P)

/-- The pole boundary for the compact reference cubic follows from the
ordinary readouts and the residue equation for its actual logarithmic lift. -/
theorem witnessFilteredRegularPoleBoundary_of_normalizedThom
    (hTop : witnessRelaxedDegreeFiveReadout h₀ h₁ hA hdet P hP hForm
      (witnessRelaxedAnalyticCochain h₀ h₁ hA hdet P hP hForm))
    (L : Basic.singularCohomology C Dtop 4 →ₗ[ℂ] relativeSingularCohomology C Ytop V 6)
    (hQ : WitnessRegularRationalOrdinaryReadout) (hC : WitnessRegularComplexResidueReadout L)
    (b : ℂ) (hb : b ≠ 0)
    (hLift : ∀ w,
      relativeCohomologyConnecting C W U 5
        (Functor.singularCohomologyPullback C e.inv 5
          (witnessCompactLiftOriginalPoleReadout h₀ h₁ hA hdet P hP hForm w)) =
      b • witnessRegularResidueFromTop L
        (witnessCompactLiftOriginalResidueReadout h₀ h₁ hA hdet P hP hForm w)) :
    WitnessFilteredRegularPoleBoundary h₀ h₁ hA hdet P hP hForm := by
  obtain ⟨a,ha,h⟩ := witnessRegularCubicThom_normalization L hQ hC
  let T := b • witnessRegularResidueFromTop L
  apply witnessFilteredRegularPoleBoundary_of_rationalNormalizedLift h₀ h₁ hA hdet P hP hForm
    hTop T (b * a) (mul_ne_zero hb ha)
  · exact hLift
  · intro x
    change b • witnessRegularResidueFromTop L _ = _
    rw [h x,smul_smul] <;> rfl

#print axioms witnessFilteredRegularPoleBoundary_of_normalizedThom

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
