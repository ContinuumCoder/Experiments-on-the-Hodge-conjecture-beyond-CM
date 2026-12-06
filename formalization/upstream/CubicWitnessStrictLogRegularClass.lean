import MumfordUpstream.CubicWitnessStrictLogOpenFactor
import MumfordUpstream.AlgebraicTruncationDerivedOpen
import MumfordUpstream.HypercohomologyPushforwardFactorization
import MumfordUpstream.AdditiveHypercohomologyPushforwardComposition
import MumfordUpstream.AlgebraicTruncationHolomorphicBettiReadout
import MumfordUpstream.CochainTwoTermFactorization
import MumfordUpstream.CubicWitnessRegularThom
import MumfordUpstream.HolomorphicTopDegreeSheaf
import MumfordUpstream.ProjectiveTruncationRegularAnalytic
import MumfordUpstream.ZariskiLowDegreeLeray

/-! The algebraic class in the strict logarithmic residue target
restricts to the original algebraic truncation on the regular open. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CubicAlgebraicFormsModel
open CubicAmbientTopology CubicAmbientSeparation CubicProjectiveTopology
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.AlgebraicFilteredBettiOpen
open MumfordUpstream.AlgebraicTruncationAnalyticClass
open MumfordUpstream.AlgebraicTruncationDerivedOpen
open MumfordUpstream.ComplexSheafPushforwardComparison
open MumfordUpstream.DerivedRestrictionAdjunction
open MumfordUpstream.LastTermHypercohomologyPushforward
open MumfordUpstream.AdditiveHolomorphicBettiReadout
open MumfordUpstream.HolomorphicTopDegreeSheaf
open MumfordUpstream.TwoTermResidueSequence
open MumfordUpstream.ProjectiveBettiPure
open MumfordUpstream.ProjectiveTruncationRegularAnalytic
open MumfordUpstream.NativeAnalyticBettiCohomology
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.Comparison.Betti.Sheaf.PushforwardInjective.Cech
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Sheaf.OpenRestriction
open OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5500000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev B := AddCommGrpCat.{0}
private abbrev S (T : TopCat.{0}) := T.Sheaf B
private abbrev Γ (T : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology T) B
local instance strictLogAdditiveDerived : HasDerivedCategory.{1} B := HasDerivedCategory.standard _
local instance strictLogSheafDerived (T : TopCat.{0}) : HasDerivedCategory.{1} (S T) :=
  HasDerivedCategory.standard _
local instance strictLogSectionsAdditive (T : TopCat.{0}) : (Γ T).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology T) B).right_adjoint_additive

private abbrev hS := witnessStrictSmooth_of_normalEquations h₀ h₁ hA hdet D hD hForm
private abbrev V := witnessStrictProjectiveVariety h₀ h₁ hA hdet D hD (hS h₀ h₁ hA hdet D hD hForm)
private abbrev X := (V h₀ h₁ hA hdet D hD hForm).toOver
private abbrev Y := witnessOriginalRegularOver
local instance strictRegularMetric : MetrizableSpace (schemeComplexPoints Y) := by
  let : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace
  let : MetrizableSpace CompactWitness := witnessInclusion_isClosedEmbedding.isEmbedding.metrizableSpace
  exact witnessOriginalRegularPointHomeomorph.symm.isEmbedding.metrizableSpace
private abbrev j : Y ⟶ X h₀ h₁ hA hdet D hD hForm :=
  witnessOriginalRegularInStrict h₀ h₁ hA hdet D hD
private abbrev T := TopCat.of (X h₀ h₁ hA hdet D hD hForm).left
private abbrev T' := TopCat.of Y.left
private abbrev f : T' ⟶ T h₀ h₁ hA hdet D hD hForm :=
  (j h₀ h₁ hA hdet D hD hForm).left.base
private abbrev P := TopCat.Sheaf.pushforward B (f h₀ h₁ hA hdet D hD hForm)
private abbrev R := TopCat.Sheaf.pullback B (f h₀ h₁ hA hdet D hD hForm)
private abbrev m := witnessStrictOrdinaryToLogPlus h₀ h₁ hA hdet D hD hForm
private abbrev C := witnessStrictLogF3Plus h₀ h₁ hA hdet D hD hForm

local instance strictLogOpenImmersion : IsOpenImmersion (j h₀ h₁ hA hdet D hD hForm).left :=
  witnessOriginalRegularInStrict_isOpenImmersion h₀ h₁ hA hdet D hD
local instance strictLogXintegral : IsIntegral (X h₀ h₁ hA hdet D hD hForm).left :=
  (V h₀ h₁ hA hdet D hD hForm).property
local instance strictLogXmetrizable : MetrizableSpace (schemeComplexPoints (X h₀ h₁ hA hdet D hD hForm)) :=
  Projective.IntegrationDerivedClass.projectivePointIntegrationMetrizable (V h₀ h₁ hA hdet D hD hForm)
local instance strictLogRestrictAdditive : (R h₀ h₁ hA hdet D hD hForm).Additive := by
  let h := preservesBinaryBiproducts_of_preservesBinaryCoproducts (R h₀ h₁ hA hdet D hD hForm)
  exact (R h₀ h₁ hA hdet D hD hForm).additive_of_preservesBinaryBiproducts
local instance strictLogPushforwardAdditive : (P h₀ h₁ hA hdet D hD hForm).Additive := ⟨by intros; rfl⟩
local instance strictLogPushforwardInjective : (P h₀ h₁ hA hdet D hD hForm).PreservesInjectiveObjects :=
  additiveSheafPushforward_preservesInjectiveObjects (f h₀ h₁ hA hdet D hD hForm)

private abbrev directOpen :=
  underlyingCochainToPushforward (f h₀ h₁ hA hdet D hD hForm)
    (algebraicTruncationOpenDirectMap (j h₀ h₁ hA hdet D hD hForm) 3)

/-- Restriction of the strict logarithmic complex via its literal
identification with the ordinary complex on the regular locus. -/
def witnessStrictLogToRegularTruncation :
    C h₀ h₁ hA hdet D hD hForm ⟶
      (P h₀ h₁ hA hdet D hD hForm).mapCochainComplexPlus.obj
        ((complexSheafUnderlying T').mapCochainComplexPlus.obj
          (algebraicTruncationPlus Y 3)) := by
  letI := witnessStrictOrdinaryToLog_originalRegular_isIso h₀ h₁ hA hdet D hD hForm
  exact factorIntoCochainDirectImage
    (TopCat.Sheaf.pullbackPushforwardAdjunction B (f h₀ h₁ hA hdet D hD hForm))
    (m h₀ h₁ hA hdet D hD hForm) (directOpen h₀ h₁ hA hdet D hD hForm)

theorem witnessStrictLogToRegularTruncation_comp :
    m h₀ h₁ hA hdet D hD hForm ≫ witnessStrictLogToRegularTruncation h₀ h₁ hA hdet D hD hForm =
      directOpen h₀ h₁ hA hdet D hD hForm := by
  letI := witnessStrictOrdinaryToLog_originalRegular_isIso h₀ h₁ hA hdet D hD hForm
  exact factorIntoCochainDirectImage_comp
    (TopCat.Sheaf.pullbackPushforwardAdjunction B (f h₀ h₁ hA hdet D hD hForm))
    (m h₀ h₁ hA hdet D hD hForm) (directOpen h₀ h₁ hA hdet D hD hForm)

def witnessStrictLogRegularTruncationHypercohomology :=
  hypercohomologyAlongPushforward (P h₀ h₁ hA hdet D hD hForm)
    (Γ (T h₀ h₁ hA hdet D hD hForm)) (Γ T')
    (additivePushforwardSectionsIso (f h₀ h₁ hA hdet D hD hForm)) 4
    (witnessStrictLogToRegularTruncation h₀ h₁ hA hdet D hD hForm)

theorem witnessStrictLogRegularTruncation_readout
    (a : algebraicTruncatedCohomology (X h₀ h₁ hA hdet D hD hForm) 4 3) :
    witnessStrictLogRegularTruncationHypercohomology h₀ h₁ hA hdet D hD hForm
      (witnessStrictAlgebraicF3LogClass h₀ h₁ hA hdet D hD hForm a) =
    (complexUnderlyingHypercohomologyIso T' (algebraicTruncationPlus Y 3) 4).hom
      (algebraicTruncationGlobalValue Y 4 3
        (restrictedTruncation (j h₀ h₁ hA hdet D hD hForm) 4 3 a)) := by
  let X₀ := X h₀ h₁ hA hdet D hD hForm
  let T₀ := T h₀ h₁ hA hdet D hD hForm
  let f₀ := f h₀ h₁ hA hdet D hD hForm
  let P₀ := P h₀ h₁ hA hdet D hD hForm
  let e := additivePushforwardSectionsIso f₀
  let p := m h₀ h₁ hA hdet D hD hForm
  let q := witnessStrictLogToRegularTruncation h₀ h₁ hA hdet D hD hForm
  let L := (complexSheafUnderlying T').mapCochainComplexPlus.obj (algebraicTruncationPlus Y 3)
  let k {K : CochainComplex.Plus (S T₀)} (i : K ⟶ P₀.mapCochainComplexPlus.obj L) :=
    hypercohomologyAlongPushforward P₀ (Γ T₀) (Γ T') e 4 i
  let u := (complexUnderlyingHypercohomologyIso T₀ (algebraicTruncationPlus X₀ 3) 4).hom
    (algebraicTruncationGlobalValue X₀ 4 3 a)
  have h₀' := ConcreteCategory.congr_hom
    (hypercohomologyAlongPushforward_precomp P₀ (Γ T₀) (Γ T') e 4 p q) u
  have h₁' := congrArg (fun i => (k i) u)
    (witnessStrictLogToRegularTruncation_comp h₀ h₁ hA hdet D hD hForm)
  exact h₀'.symm.trans (h₁'.trans
    (evaluateAlgebraicTruncation_open_underlying (j h₀ h₁ hA hdet D hD hForm) 4 3 a))

private abbrev Z := schemePointSpace Y
private abbrev E := RegularSmoothness.NativeModel Y
private abbrev e : Z ⟶ T' := Analytification.Base.analytificationMap Y
local instance strictRegularChart : ChartedSpace E Z :=
  inferInstanceAs (ChartedSpace E (schemeComplexPoints Y))
local instance strictRegularManifold : IsManifold 𝓘(ℂ,E) ∞ Z :=
  inferInstanceAs (IsManifold 𝓘(ℂ,E) ∞ (schemeComplexPoints Y))
local instance strictRegularFiniteR : FiniteDimensional ℝ E := by
  change FiniteDimensional ℝ (Fin _ → ℂ)
  infer_instance
local instance strictRegularFiniteC : FiniteDimensional ℂ E := by
  change FiniteDimensional ℂ (Fin _ → ℂ)
  infer_instance
local instance strictRegularContractible : StronglyLocallyContractibleSpace Z :=
  stronglyLocallyContractibleSpace_of_chartedSpace E Z
local instance strictRegularPointSpaceMetric : MetrizableSpace Z :=
  inferInstanceAs (MetrizableSpace (schemeComplexPoints Y))

private abbrev g := e ≫ f h₀ h₁ hA hdet D hD hForm
private abbrev G := TopCat.Sheaf.pushforward B (g h₀ h₁ hA hdet D hD hForm)
local instance strictRegularPushforward (U V : TopCat.{0}) (p : U ⟶ V) :
    (TopCat.Sheaf.pushforward B p).Additive := ⟨by intros; rfl⟩
local instance strictRegularPushforwardInj (U V : TopCat.{0}) (p : U ⟶ V) :
    (TopCat.Sheaf.pushforward B p).PreservesInjectiveObjects := additiveSheafPushforward_preservesInjectiveObjects p
private abbrev K' := additiveHolomorphicPlus Z E
private abbrev L' := (G h₀ h₁ hA hdet D hD hForm).mapCochainComplexPlus.obj K'

private def strictToRegularHolomorphic :
    C h₀ h₁ hA hdet D hD hForm ⟶ L' h₀ h₁ hA hdet D hD hForm :=
  additiveCochainPushforwardComp e (f h₀ h₁ hA hdet D hD hForm)
    (witnessStrictLogToRegularTruncation h₀ h₁ hA hdet D hD hForm)
    (underlyingCochainToPushforward e (algebraicTruncationHolomorphicDirectMap Y 3))

private theorem regularHolomorphicAboveFour (k : ℤ) (hk : 4 < k) :
    IsZero ((L' h₀ h₁ hA hdet D hD hForm).obj.X k) := by
  have hn : (k.toNat : ℤ) = k := by omega
  rw [← hn]
  have hDim : Module.finrank ℂ E < k.toNat := by
    rw [witnessRegularDivisorNativeModel_finrank]
    omega
  exact (G h₀ h₁ hA hdet D hD hForm).map_isZero (additiveHolomorphicPlus_term_isZero E Z hDim)

/-- The degree-three and degree-four coefficients used for residue
have the same holomorphic realization on the original regular cubic. -/
def witnessStrictResidueToRegularHolomorphic :=
  factorThroughInitialTwoTerm 4 (witnessStrictLogFirstTwo h₀ h₁ hA hdet D hD hForm)
    (strictToRegularHolomorphic h₀ h₁ hA hdet D hD hForm)
    (witnessStrictLogFirstTwo_f_isIso h₀ h₁ hA hdet D hD hForm 3 (Or.inl rfl))
    (witnessStrictLogFirstTwo_f_isIso h₀ h₁ hA hdet D hD hForm 4 (Or.inr rfl))
    (regularHolomorphicAboveFour h₀ h₁ hA hdet D hD hForm)

theorem witnessStrictResidueToRegularHolomorphic_comp :
    witnessStrictLogFirstTwo h₀ h₁ hA hdet D hD hForm ≫
      witnessStrictResidueToRegularHolomorphic h₀ h₁ hA hdet D hD hForm =
    strictToRegularHolomorphic h₀ h₁ hA hdet D hD hForm := by
  let K := C h₀ h₁ hA hdet D hD hForm
  letI : K.obj.IsStrictlyGE ((4 : ℤ) - 1) :=
    AlgebraicExteriorModuleSheaf.cartierLogFiltered_isStrictlyGE _ _ 3
  exact factorThroughInitialTwoTerm_comp 4 _ _ _ _ _

def witnessStrictResidueRegularBetti :=
  hypercohomologyAlongPushforward (G h₀ h₁ hA hdet D hD hForm)
    (Γ (T h₀ h₁ hA hdet D hD hForm)) (Γ Z)
    (additivePushforwardSectionsIso (g h₀ h₁ hA hdet D hD hForm)) 4
    (witnessStrictResidueToRegularHolomorphic h₀ h₁ hA hdet D hD hForm) ≫
  (additiveHolomorphicBettiIso Z E 4).hom

/-- Reading the strict residue's two coefficients on the genuine regular
divisor recovers the Betti restriction of the original projective class. -/
theorem witnessStrictResidueRegularBetti_algebraicTruncation
    (a : algebraicTruncatedCohomology (X h₀ h₁ hA hdet D hD hForm) 4 3) :
    witnessStrictResidueRegularBetti h₀ h₁ hA hdet D hD hForm
      ((DerivedCategory.Plus.Q ⋙ (Γ (T h₀ h₁ hA hdet D hD hForm)).rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor B 4).map (witnessStrictLogFirstTwo h₀ h₁ hA hdet D hD hForm)
        (witnessStrictAlgebraicF3LogClass h₀ h₁ hA hdet D hD hForm a)) =
    schemeBettiMap (ModuleCat.of ℂ ℂ) 4 (j h₀ h₁ hA hdet D hD hForm)
      (projectiveTruncationBettiClass (V h₀ h₁ hA hdet D hD hForm) 4 3 a) := by
  let j₀ := j h₀ h₁ hA hdet D hD hForm
  let f₀ := f h₀ h₁ hA hdet D hD hForm
  let T₀ := T h₀ h₁ hA hdet D hD hForm
  let G₀ := G h₀ h₁ hA hdet D hD hForm
  let ρ := additivePushforwardSectionsIso (g h₀ h₁ hA hdet D hD hForm)
  let z := witnessStrictAlgebraicF3LogClass h₀ h₁ hA hdet D hD hForm a
  let p := witnessStrictLogFirstTwo h₀ h₁ hA hdet D hD hForm
  let r := witnessStrictResidueToRegularHolomorphic h₀ h₁ hA hdet D hD hForm
  let u := witnessStrictLogToRegularTruncation h₀ h₁ hA hdet D hD hForm
  let v := underlyingCochainToPushforward e (algebraicTruncationHolomorphicDirectMap Y 3)
  let β := (additiveHolomorphicBettiIso Z E 4).hom
  let G₄ := DerivedCategory.Plus.Q ⋙ (Γ T₀).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor B 4
  let k {K : CochainComplex.Plus (S T₀)}
      (i : K ⟶ G₀.mapCochainComplexPlus.obj K') :=
    hypercohomologyAlongPushforward G₀ (Γ T₀) (Γ Z) ρ 4 i
  let w := (DerivedCategory.Plus.homologyFunctor B 4).map
    (additiveGlobalPushforwardMap e (algebraicTruncationHolomorphicDirectMap Y 3))
  have hFactor := (hypercohomologyAlongPushforward_precomp G₀ (Γ T₀) (Γ Z) ρ 4 p r).symm
  have hCochain := congrArg (fun b => k b)
    (witnessStrictResidueToRegularHolomorphic_comp h₀ h₁ hA hdet D hD hForm)
  have hComposite := additiveHypercohomologyAlongPushforward_comp e f₀ 4 u v
  have hs : k r (G₄.map p z) = w (witnessStrictLogRegularTruncationHypercohomology h₀ h₁ hA hdet D hD hForm z) :=
    ConcreteCategory.congr_hom (hFactor.trans (hCochain.trans hComposite)) z
  have ht := congrArg w (witnessStrictLogRegularTruncation_readout h₀ h₁ hA hdet D hD hForm a)
  have hB := evaluateAdditiveHolomorphicTruncation_Betti Y 4 3 (restrictedTruncation j₀ 4 3 a)
  have hP := projectiveTruncation_regular_analytic (V h₀ h₁ hA hdet D hD hForm) j₀ 4 3 a
  have hN := nativeAnalyticBettiIso_algebraicTruncation Y 4 3 (restrictedTruncation j₀ 4 3 a)
  change β (k r (G₄.map p z)) = _
  exact (congrArg β (hs.trans ht)).trans (hB.trans (hN.symm.trans hP))

#print axioms witnessStrictLogToRegularTruncation_comp
#print axioms witnessStrictLogRegularTruncation_readout
#print axioms witnessStrictResidueToRegularHolomorphic_comp
#print axioms witnessStrictResidueRegularBetti_algebraicTruncation

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
