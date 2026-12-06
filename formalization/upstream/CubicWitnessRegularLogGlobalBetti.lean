import MumfordUpstream.CubicWitnessRegularLogOrdinaryComparison
import MumfordUpstream.CubicWitnessNativeCompactLogGlobal
import MumfordUpstream.AdditiveDerivedGammaEvaluation
import MumfordUpstream.ComplexLocalizationHomeomorphismBetti
import MumfordUpstream.AbsoluteHolomorphicLocallyConstant
import MumfordUpstream.CubicWitnessRegularComplementTransport

/-! Taking global sections of the original log comparison gives the
ordinary Betti readout of its compact logarithmic lift. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MumfordUpstream.CubicAlgebraicAmbient MumfordUpstream.CubicAmbientSeparation
open MumfordUpstream.AlgebraicExteriorModuleSheaf MumfordUpstream.ComplexSupportInjective
open MumfordUpstream.AdditiveDerivedGammaEvaluation MumfordUpstream.AdditiveOpenGlobalRectangle
open MumfordUpstream.AdditiveHolomorphicBettiReadout MumfordUpstream.AbsoluteHolomorphicBettiCoefficients
open MumfordUpstream.DerivedPushforwardCoefficient MumfordUpstream.ComplexSheafPushforwardComparison
open MumfordUpstream.LastTermHypercohomologyPushforward MumfordUpstream.ZariskiLowDegreeLeray
open MumfordUpstream.ComplexLocalizationAbsoluteSource MumfordUpstream.PositiveCochainDerivedDirectImage
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicTopology.Cohomology.Singular OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev UC : ModuleCat.{0} ℂ ⥤ Ab := forget₂ _ _
private abbrev Y := witnessRegularAmbientOver
private abbrev W := witnessOriginalComplementOver
private abbrev T := schemeComplexPointsFunctor.obj Y
private abbrev X := TopCat.of (schemeComplexPoints W)
private abbrev U := witnessRegularLocalizationOpen
private abbrev S := (Opens.toTopCat T).obj U
private abbrev J := schemeComplexPointsFunctor.map witnessOriginalComplementInRegular
private abbrev A (Z : TopCat.{0}) := Z.Sheaf Ab
private abbrev Γ (Z : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology Z) Ab
private abbrev E (Z : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Z
private abbrev P := TopCat.Sheaf.pushforward Ab J
local instance logGlobalDerived (Z : TopCat.{0}) : HasDerivedCategory (A Z) := HasDerivedCategory.standard _
local instance logGlobalCoeffDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance logGlobalGammaAdd (Z : TopCat.{0}) : (Γ Z).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology Z) Ab).right_adjoint_additive
local instance logGlobalGammaTAdd : (Γ T).Additive := logGlobalGammaAdd T
local instance logGlobalGammaXAdd : (Γ X).Additive := logGlobalGammaAdd X
local instance logGlobalEvalAdd (Z : TopCat.{0}) : (E Z).Additive := ⟨by intros; rfl⟩
local instance logGlobalPushAdd : P.Additive := ⟨by intros; rfl⟩
local instance logGlobalPushInj : P.PreservesInjectiveObjects := sheafPushforward_preservesInjectiveObjects J
local instance logGlobalCompactIntegral : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance logGlobalRegularNonempty : Nonempty Y.left :=
  Nonempty.map witnessRegularDivisorInclusion.left (inferInstance : Nonempty witnessOriginalRegularOver.left)
local instance logGlobalRegularIntegral : IsIntegral Y.left := isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance logGlobalCartierMono (q : ℕ) : Mono
    (analyticCartierLogOrdinaryTermMap witnessOriginalComplementInRegular
      witnessRegularDivisorInclusion.left.ker.subschemeι
      witnessOriginalRegularLogBoundary_invertible witnessRegularLogBoundary_disjoint q) :=
  witnessRegularAnalyticLogOrdinary_mono q
local instance logGlobalModelFinite : FiniteDimensional ℝ (RegularSmoothness.NativeModel W) := by
  change FiniteDimensional ℝ (Fin _ → ℂ)
  infer_instance
local instance logGlobalMetricX : MetrizableSpace X := by
  let : MetrizableSpace CubicAmbientTopology.CompactAmbient := compactAmbient_metrizableSpace
  exact witnessOriginalComplementHomeomorph.symm.isEmbedding.metrizableSpace
local instance logGlobalMetricY : MetrizableSpace T := by
  let : MetrizableSpace CubicAmbientTopology.CompactAmbient := compactAmbient_metrizableSpace
  exact witnessRegularAmbientPointHomeomorph.symm.isEmbedding.metrizableSpace
local instance logGlobalMetricS : MetrizableSpace S := Topology.IsEmbedding.subtypeVal.metrizableSpace
local instance logGlobalContractibleX : StronglyLocallyContractibleSpace X :=
  stronglyLocallyContractibleSpace_of_chartedSpace (RegularSmoothness.NativeModel W) (schemeComplexPoints W)
local instance logGlobalContractibleS : StronglyLocallyContractibleSpace S :=
  stronglyLocallyContractibleSpace_opens_of_chartedSpace
    (RegularSmoothness.NativeModel Y) (schemeComplexPoints Y) U
local instance logGlobalPathX : LocallyPathConnectedSpace X :=
  locallyPathConnectedSpace_of_chartedSpace (RegularSmoothness.NativeModel W) (schemeComplexPoints W)
local instance logGlobalPathS : LocallyPathConnectedSpace S := by
  let hp : LocallyPathConnectedSpace (schemeComplexPoints Y) := locallyPathConnectedSpace_of_chartedSpace
    (RegularSmoothness.NativeModel Y) (schemeComplexPoints Y)
  exact @IsOpen.locallyPathConnectedSpace T _ hp U U.isOpen

private abbrev Q (Z : TopCat.{0}) := DerivedCategory.Plus.Q (C := A Z)
private abbrev R := P.rightDerivedFunctorPlus
private abbrev G (Z : TopCat.{0}) := (Γ Z).rightDerivedFunctorPlus
private abbrev G₀ (Z : TopCat.{0}) := (E Z).rightDerivedFunctorPlus
private abbrev H := DerivedCategory.Plus.homologyFunctor Ab 5
private abbrev M := (Q T).obj (positiveComplex witnessRegularAnalyticLogCochain)
private abbrev L := additiveHolomorphicPlus X (RegularSmoothness.NativeModel W)
private abbrev O := (Q X).obj L
private abbrev C₀ := (Q X).obj (positiveComplex ((CochainComplex.single₀ (A X)).obj (complexSupportConstant X)))
private abbrev τ (Z : TopCat.{0}) := (derivedGammaEvaluationIso Z).hom
private abbrev e : X ≅ S := TopCat.isoOfHomeo witnessRegularComplementPointHomeomorphism
private abbrev d := (derivedRestrictionThroughHomeomorphism U e J witnessRegularComplement_topologicalInclusion).hom
private abbrev ζ := (complexBettiToLocalizationOpen T U 5).inv ≫
  UC.map (Functor.singularCohomologyPullback C (Opens.inclusionTopIso S).inv 5)
private abbrev v := witnessRegularAnalyticLogOrdinaryPlus witnessRegularAnalyticLogDifferential
private abbrev r := (Q T).map v ≫ P.rightDerivedFunctorPlusUnit.app L
private abbrev θ : R ⋙ G T ⟶ G X := by
  letI : (Γ T).Additive := logGlobalGammaTAdd
  letI : (Γ X).Additive := logGlobalGammaXAdd
  exact (derivedPushSectionsIso P (Γ T) (Γ X) (additivePushforwardSectionsIso J)).hom
private abbrev θ₀ := (additiveDerivedSections_pushforwardIso J).hom
private abbrev f := (Q X).map (holomorphicUnderlyingPositiveIso X (RegularSmoothness.NativeModel W)).hom
private abbrev a := (ordinaryHolomorphicComplexConstantIso W).hom ≫ (Q X).map (constantCochainPlusIso W).inv
private abbrev k := f ≫ a
private abbrev β := additiveHolomorphicBettiIso X (RegularSmoothness.NativeModel W) 5
private abbrev β₀ := complexBettiToPositiveConstant X 5

theorem witnessRegularLogGlobal_Betti :
    H.map ((τ T).app M) ≫ (G₀ T ⋙ H).map witnessRegularLogLocalizationMap ≫ ζ =
      witnessRegularNativeLogOrdinaryHypercohomology ≫ β.hom ≫
        UC.map (Functor.singularCohomologyPullback C e.inv 5) := by
  have hmap : witnessRegularLogLocalizationMap = r ≫ R.map k ≫ d := by
    exact witnessRegularLogLocalizationMap_factor.trans
      ((congrArg (· ≫ d) witnessRegularLogStandardComparison_factor).trans (Category.assoc _ _ _))
  have hθ := derivedGammaEvaluation_pushforward J O
  have hθ₁ : (τ T).app (R.obj O) ≫ θ₀.app O = θ.app O ≫ (τ X).app O := hθ.symm
  have hθ₂ : (G₀ T).map (R.map k) ≫ θ₀.app C₀ = θ₀.app O ≫ (G₀ X).map k :=
    θ₀.naturality k
  have hτ : (τ T).app M ≫ (G₀ T).map r = (G T).map r ≫ (τ T).app (R.obj O) :=
    ((τ T).naturality r).symm
  have hτ' : (τ X).app O ≫ (G₀ X).map k = (G X).map k ≫ (τ X).app C₀ :=
    ((τ X).naturality k).symm
  have hAbs : H.map ((τ X).app C₀) ≫ β₀.inv = (absoluteStandardComplexBettiIso X 5).hom :=
    (absoluteStandardComplexBettiIso_hom_positiveConstant X 5).symm
  have hb : (G X ⋙ H).map k ≫ (absoluteStandardComplexBettiIso X 5).hom = β.hom := by
    let α := (G X ⋙ H).mapIso ((Q X).mapIso (holomorphicUnderlyingPositiveIso X (RegularSmoothness.NativeModel W)))
    have h := ordinaryHolomorphicComplexConstantIso_Betti W 5
    change (G X ⋙ H).map a ≫ (absoluteStandardComplexBettiIso X 5).hom = α.inv ≫ β.hom at h
    rw [(G X ⋙ H).map_comp,Category.assoc,h]
    exact α.hom_inv_id_assoc _
  letI : MetrizableSpace ((Opens.toTopCat T).obj U) := logGlobalMetricS
  letI : LocallyPathConnectedSpace ((Opens.toTopCat T).obj U) := logGlobalPathS
  letI : StronglyLocallyContractibleSpace ((Opens.toTopCat T).obj U) := logGlobalContractibleS
  let u := UC.map (Functor.singularCohomologyPullback C e.inv 5)
  have hRead : (G₀ T ⋙ H).map d ≫ ζ = H.map (θ₀.app C₀) ≫ β₀.inv ≫ u :=
    ordinaryLocalizationOpen_readout_homeomorphism U e J witnessRegularComplement_topologicalInclusion 5
  have hEq : (τ T).app M ≫ (G₀ T).map r ≫ (G₀ T).map (R.map k) ≫ θ₀.app C₀ =
      ((G T).map r ≫ θ.app O) ≫ (G X).map k ≫ (τ X).app C₀ := by
    rw [← Category.assoc ((τ T).app M),hτ]
    simp only [Category.assoc,hθ₂,reassoc_of% hθ₁,hτ']
  have hLhs :
      H.map ((τ T).app M) ≫ (G₀ T ⋙ H).map witnessRegularLogLocalizationMap ≫ ζ =
        H.map ((τ T).app M ≫ (G₀ T).map r ≫ (G₀ T).map (R.map k) ≫ θ₀.app C₀) ≫ β₀.inv ≫ u := by
    rw [hmap,(G₀ T ⋙ H).map_comp r,(G₀ T ⋙ H).map_comp (R.map k)]
    simp only [H.map_comp,Category.assoc]
    exact congrArg (fun z => H.map ((τ T).app M) ≫ H.map ((G₀ T).map r) ≫
      H.map ((G₀ T).map (R.map k)) ≫ z) hRead
  refine hLhs.trans ?_
  rw [hEq]
  change H.map (((G T).map r ≫ θ.app O) ≫ (G X).map k ≫ (τ X).app C₀) ≫ β₀.inv ≫ u = _
  simp only [H.map_comp, Category.assoc, reassoc_of% hAbs]
  have hB : H.map ((G X).map k) ≫ (absoluteStandardComplexBettiIso X 5).hom = β.hom := hb
  rw [reassoc_of% hB]
  change H.map ((G T).map r) ≫ H.map (θ.app O) ≫ β.hom ≫ u =
    H.map ((G T).map r ≫ θ.app O) ≫ β.hom ≫ u
  rw [H.map_comp,Category.assoc]

#print axioms witnessRegularLogGlobal_Betti

/-- The usual relative complement source uses the same original
ordinary Betti class, via the literal map of the nested top open. -/
theorem witnessRegularLogGlobal_relativeBetti :
    H.map ((τ T).app M) ≫ (G₀ T ⋙ H).map witnessRegularLogLocalizationMap =
      witnessRegularNativeLogOrdinaryHypercohomology ≫ β.hom ≫
        UC.map (Functor.singularCohomologyPullback C witnessRegularSchemeTopComplementMap 5) ≫
        complexRelativeComplementDerivedReadout T U 5 := by
  let a := complexBettiToLocalizationOpen T U 5
  let i := Opens.inclusionTopIso S
  let F := fun f : S ⟶ X => UC.map (Functor.singularCohomologyPullback C f 5)
  let l := UC.map (Functor.singularCohomologyPullback C i.inv 5)
  let l' := UC.map (Functor.singularCohomologyPullback C i.hom 5)
  let u := relativeTopComplementMap T U
  let v := witnessRegularSchemeTopComplementMap
  let z := witnessRegularNativeLogOrdinaryHypercohomology ≫ β.hom
  have hll : l ≫ l' = 𝟙 _ := by
    change UC.map (Functor.singularCohomologyPullback C i.inv 5) ≫
      UC.map (Functor.singularCohomologyPullback C i.hom 5) = _
    rw [← UC.map_comp,← Functor.singularCohomologyPullback_comp,i.hom_inv_id,
      Functor.singularCohomologyPullback_id,UC.map_id]
  have hcomp : UC.map (Functor.singularCohomologyPullback C v 5) ≫
      UC.map (Functor.singularCohomologyPullback C u 5) = F e.inv := by
    rw [← UC.map_comp,← Functor.singularCohomologyPullback_comp,witnessRegularSchemeTopComplementMap_comp]
  let f := H.map ((τ T).app M) ≫ (G₀ T ⋙ H).map witnessRegularLogLocalizationMap
  have h : f ≫ a.inv ≫ l = z ≫ F e.inv :=
    (Category.assoc _ _ _).trans (by
      rw [← Category.assoc]
      exact (Category.assoc _ _ _).trans witnessRegularLogGlobal_Betti)
  change f = z ≫ UC.map (Functor.singularCohomologyPullback C v 5) ≫
    UC.map (Functor.singularCohomologyPullback C u 5) ≫ l' ≫ a.hom
  calc
    f = (f ≫ a.inv ≫ l) ≫ l' ≫ a.hom := by
      simp only [Category.assoc,← Category.assoc l,hll,Category.id_comp,a.inv_hom_id]
      exact (Category.comp_id f).symm
    _ = _ := by
      rw [h]
      simp only [Category.assoc,← Category.assoc (UC.map (Functor.singularCohomologyPullback C v 5)),hcomp]

#print axioms witnessRegularLogGlobal_relativeBetti

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
