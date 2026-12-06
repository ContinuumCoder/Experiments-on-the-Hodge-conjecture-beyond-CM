import MumfordUpstream.CubicWitnessNativeCompactLogGlobal
import MumfordUpstream.CubicWitnessCompactClosedRegularAnalyticRestriction
import MumfordUpstream.CubicWitnessResidueAndPoleBetti

/-! Interpretation of a compatible actual signed regular residue on
the same compact logarithmic class. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CubicAlgebraicFormsModel CubicAmbientTopology CubicAmbientSeparation CubicProjectiveTopology
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.PositiveCochainDerivedDirectImage
open MumfordUpstream.ClosedZariskiHypercohomology MumfordUpstream.ZariskiLowDegreeLeray
open MumfordUpstream.HypercohomologyCochainShift MumfordUpstream.LastTermHypercohomologyPushforward
open MumfordUpstream.AdditiveHolomorphicBettiReadout
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible
open OAI.AlgebraicTopology.Cohomology.Singular
open scoped Manifold ContDiff

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3900000
set_option maxRecDepth 14000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Γ (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) Ab
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward Ab f
local instance compactLogResidueGroupDerived : HasDerivedCategory.{1} Ab := HasDerivedCategory.standard _
local instance compactLogResidueSheafDerived (X : TopCat.{0}) : HasDerivedCategory.{1} (X.Sheaf Ab) :=
  HasDerivedCategory.standard _
local instance compactLogResidueSections (X : TopCat.{0}) : (Γ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Ab).right_adjoint_additive
local instance compactLogResiduePushAdd {X Y : TopCat.{0}} (p : X ⟶ Y) : (P p).Additive :=
  ⟨by intros; rfl⟩
local instance compactLogResiduePushInj {X Y : TopCat.{0}} (p : X ⟶ Y) : (P p).PreservesInjectiveObjects :=
  sheafPushforward_preservesInjectiveObjects p

private abbrev D₀ := witnessOriginalRegularOver
private abbrev V := schemePointSpace D₀
private abbrev W := TopCat.of (schemeComplexPoints witnessRegularAmbientOver)
private abbrev E := RegularSmoothness.NativeModel D₀
private abbrev i := schemeComplexPointsFunctor.map witnessRegularDivisorInclusion

local instance compactLogResidueVDerived : HasDerivedCategory.{1} (V.Sheaf Ab) := HasDerivedCategory.standard _
local instance compactLogResidueWDerived : HasDerivedCategory.{1} (W.Sheaf Ab) := HasDerivedCategory.standard _
local instance compactLogResidueiAdd : (P i).Additive := ⟨by intros; rfl⟩
local instance compactLogResidueiInj : (P i).PreservesInjectiveObjects := compactLogResiduePushInj _
local instance compactLogResidueWSections : (Γ W).Additive := compactLogResidueSections _
local instance compactLogResidueVSections : (Γ V).Additive := compactLogResidueSections _
local instance compactLogResidueVChart : ChartedSpace E V :=
  inferInstanceAs (ChartedSpace E (schemeComplexPoints D₀))
local instance compactLogResidueVManifold : IsManifold 𝓘(ℂ,E) ∞ V :=
  inferInstanceAs (IsManifold 𝓘(ℂ,E) ∞ (schemeComplexPoints D₀))
local instance compactLogResidueVFiniteReal : FiniteDimensional ℝ E := inferInstanceAs (FiniteDimensional ℝ (Fin _ → ℂ))
local instance compactLogResidueVFiniteComplex : FiniteDimensional ℂ E := inferInstanceAs (FiniteDimensional ℂ (Fin _ → ℂ))
local instance compactLogResidueVLocallyContractible : StronglyLocallyContractibleSpace V :=
  stronglyLocallyContractibleSpace_of_chartedSpace E V
local instance compactLogResidueVMetric : MetrizableSpace V := by
  let : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace
  let : MetrizableSpace CompactWitness := witnessInclusion_isClosedEmbedding.isEmbedding.metrizableSpace
  exact witnessOriginalRegularPointHomeomorph.symm.isEmbedding.metrizableSpace

private abbrev K := positiveComplex witnessRegularAnalyticClosedCochains
private abbrev L := additiveHolomorphicPlus V E

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev T := (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel.toTopCat
private abbrev a := witnessRegularAnalytificationToCompactZariski h₀ h₁ hA hdet D hD
private abbrev S := witnessCompactResidueTwoTermSequence h₀ h₁ hA hdet D hD hForm
private abbrev α := witnessCompactLogToNativeRegularAnalytic h₀ h₁ hA hdet D hD hForm
private abbrev τ := witnessCompactClosedRegularAnalyticRestriction h₀ h₁ hA hdet D hD hForm
private abbrev H (X : TopCat.{0}) := DerivedCategory.Plus.Q ⋙ (Γ X).rightDerivedFunctorPlus ⋙
  DerivedCategory.Plus.homologyFunctor Ab 5

local instance compactLogResidueTDerived : HasDerivedCategory.{1} ((T h₀ h₁ hA hdet D hD).Sheaf Ab) :=
  HasDerivedCategory.standard _
local instance compactLogResidueTSections : (Γ (T h₀ h₁ hA hdet D hD)).Additive :=
  compactLogResidueSections _
local instance compactLogResidueaAdd : (P (a h₀ h₁ hA hdet D hD)).Additive := ⟨by intros; rfl⟩
local instance compactLogResidueaZero : (P (a h₀ h₁ hA hdet D hD)).PreservesZeroMorphisms := ⟨by intros; rfl⟩
local instance compactLogResidueaInj : (P (a h₀ h₁ hA hdet D hD)).PreservesInjectiveObjects :=
  compactLogResiduePushInj _

private abbrev R := (P (a h₀ h₁ hA hdet D hD)).mapCochainComplexPlus
private abbrev σ := (hypercohomologyCochainShiftIso (Γ V) (-1) 5 4 (by decide)).hom.app L
private abbrev β := (additiveHolomorphicBettiIso V E 4).hom

def witnessNativeRegularClosedBetti :
    (H W).obj (K⟦(-1 : ℤ)⟧) ⟶
      (forget₂ (ModuleCat.{0} ℂ) Ab).obj (Basic.singularCohomology (ModuleCat.of ℂ ℂ) V 4) := by
  letI : (Γ W).Additive := compactLogResidueWSections
  letI : (Γ V).Additive := compactLogResidueVSections
  letI : (P i).Additive := compactLogResidueiAdd
  let a := hypercohomologyAlongPushforward (P i) (Γ W) (Γ V)
    (sheafPushforwardGlobalSectionsIso i) 5
    (closedAnalyticResidueDescentIso i witnessRegularClosedHolomorphicPlusIso).hom
  exact a ≫ σ ≫ β

theorem witnessCompactRegularNativeLogHypercohomology_residue
    {N : CochainComplex.Plus (W.Sheaf Ab)}
    (z : (S h₀ h₁ hA hdet D hD hForm).X₂ ⟶ (R h₀ h₁ hA hdet D hD).obj N)
    (ρ : N ⟶ K⟦(-1 : ℤ)⟧)
    (hz : z ≫ (R h₀ h₁ hA hdet D hD).map ρ =
      (S h₀ h₁ hA hdet D hD hForm).g ≫ τ h₀ h₁ hA hdet D hD hForm)
    (w : (H (T h₀ h₁ hA hdet D hD)).obj (S h₀ h₁ hA hdet D hD hForm).X₂) :
    witnessNativeRegularClosedBetti
      ((H W).map ρ (hypercohomologyAlongPushforward (P (a h₀ h₁ hA hdet D hD))
        (Γ (T h₀ h₁ hA hdet D hD)) (Γ W) (sheafPushforwardGlobalSectionsIso (a h₀ h₁ hA hdet D hD)) 5 z w)) =
    witnessCompactLiftOriginalResidueReadout h₀ h₁ hA hdet D hD hForm w := by
  let a₀ := a h₀ h₁ hA hdet D hD
  let T₀ := T h₀ h₁ hA hdet D hD
  let H₀ := H T₀
  let τ₀ := τ h₀ h₁ hA hdet D hD hForm
  let g := (S h₀ h₁ hA hdet D hD hForm).g
  let J := fun {M : CochainComplex.Plus (T₀.Sheaf Ab)} {N : CochainComplex.Plus (W.Sheaf Ab)}
      (x : M ⟶ (R h₀ h₁ hA hdet D hD).obj N) =>
    hypercohomologyAlongPushforward (P a₀) (Γ T₀) (Γ W) (sheafPushforwardGlobalSectionsIso a₀) 5 x
  have h := (hypercohomologyAlongPushforward_postcomp (P a₀) (Γ T₀) (Γ W)
    (sheafPushforwardGlobalSectionsIso a₀) 5 z ρ).symm.trans
      ((congrArg (fun f => J f) hz).trans
        (hypercohomologyAlongPushforward_precomp (P a₀) (Γ T₀) (Γ W)
          (sheafPushforwardGlobalSectionsIso a₀) 5 g τ₀))
  have h' := ConcreteCategory.congr_hom h w
  have hB := ConcreteCategory.congr_hom
    (witnessCompactClosedRegularAnalyticRestriction_Betti h₀ h₁ hA hdet D hD hForm) (H₀.map g w)
  exact (congrArg (fun u => witnessNativeRegularClosedBetti u) h').trans hB

#print axioms witnessCompactRegularNativeLogHypercohomology_residue

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient

