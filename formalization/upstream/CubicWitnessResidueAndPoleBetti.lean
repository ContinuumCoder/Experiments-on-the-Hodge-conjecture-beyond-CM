import MumfordUpstream.CubicWitnessRelaxedDerivedBetti
import MumfordUpstream.CubicWitnessRelaxedAnalyticCochain
import MumfordUpstream.CubicWitnessCompactResidueBettiReadout
import MumfordUpstream.CubicWitnessOriginalFullPoleBetti

/-! One compact logarithmic lift yields the strict residue class and
the pole class on the full original complement. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAmbientTopology CubicProjectiveTopology
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.AdditiveHolomorphicBettiReadout MumfordUpstream.ProjectiveBettiPure
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4600000
set_option maxRecDepth 15000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev Ab := AddCommGrpCat.{0}
private abbrev Sh (Z : TopCat.{0}) := Z.Sheaf Ab
private abbrev Γ₀ (Z : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology Z) Ab
local instance pairedReadoutAdditiveDerived : HasDerivedCategory.{1} Ab := HasDerivedCategory.standard _
local instance pairedReadoutTopSheaf (Z : TopCat.{0}) : HasDerivedCategory.{1} (Sh Z) :=
  HasDerivedCategory.standard _
local instance pairedReadoutSectionsAdditive (Z : TopCat.{0}) : (Γ₀ Z).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology Z) Ab).right_adjoint_additive
private abbrev H (Z : TopCat.{0}) (n : ℤ) :=
  DerivedCategory.Plus.Q ⋙ (Γ₀ Z).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor Ab n

private abbrev Y := (witnessCompactModification h₀ h₁ hA hdet D hD).globalModel.toTopCat
private abbrev R := witnessCompactResidueTwoTermSequence h₀ h₁ hA hdet D hD hForm
private abbrev U := witnessModificationComplementOver h₀ h₁ hA hdet D hD
private abbrev Ω := Open.AffineIsoEvaluation.analyticOpen (U h₀ h₁ hA hdet D hD) ⊤
private abbrev T := TopCat.of (↥(Ω h₀ h₁ hA hdet D hD))
private abbrev F := RegularSmoothness.NativeModel (U h₀ h₁ hA hdet D hD)
private abbrev V := witnessStrictProjectiveVariety h₀ h₁ hA hdet D hD
  (witnessStrictSmooth_of_normalEquations h₀ h₁ hA hdet D hD hForm)
private abbrev J := witnessStrictCartier_of_normalEquations h₀ h₁ hA hdet D hD hForm
private abbrev W := (H (Y h₀ h₁ hA hdet D hD) 5).obj (R h₀ h₁ hA hdet D hD hForm).X₂
private abbrev b := witnessRelaxedAnalyticCochain h₀ h₁ hA hdet D hD hForm
private abbrev t := witnessCompactResidueToRelaxed h₀ h₁ hA hdet D hD hForm
private abbrev A₀ := TopCat.of (schemeComplexPoints witnessOriginalComplementOver)
private abbrev O := (ambientComplement : Set ambientTop)
private abbrev j : A₀ ⟶ TopCat.of (↥O) :=
  (TopCat.isoOfHomeo (X := TopCat.of (↥O)) (Y := A₀) witnessOriginalComplementHomeomorph).inv

local instance sameLiftModelFinite : FiniteDimensional ℝ (F h₀ h₁ hA hdet D hD) := by
  change FiniteDimensional ℝ (Fin _ → ℂ)
  infer_instance
local instance sameLiftTopMetrizable : MetrizableSpace (T h₀ h₁ hA hdet D hD) := by
  let : MetrizableSpace CompactAmbient := CubicAmbientSeparation.compactAmbient_metrizableSpace
  let : MetrizableSpace (schemeComplexPoints witnessOriginalComplementOver) :=
    witnessOriginalComplementHomeomorph.symm.isEmbedding.metrizableSpace
  let p := witnessModificationComplementProjection h₀ h₁ hA hdet D hD
  let : IsIso p.left := inferInstanceAs (IsIso ((Over.forget _).map p))
  let : IsOpenImmersion p.left := inferInstance
  let : MetrizableSpace (schemeComplexPoints (U h₀ h₁ hA hdet D hD)) :=
    (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion p).isEmbedding.metrizableSpace
  have h : Topology.IsEmbedding (Subtype.val : (↥(Ω h₀ h₁ hA hdet D hD)) → schemeComplexPoints (U h₀ h₁ hA hdet D hD)) :=
    Topology.IsEmbedding.subtypeVal
  exact h.metrizableSpace
local instance sameLiftTopContractible : StronglyLocallyContractibleSpace (T h₀ h₁ hA hdet D hD) :=
  OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible.stronglyLocallyContractibleSpace_opens_of_chartedSpace
    (F h₀ h₁ hA hdet D hD) (TopCat.of (schemeComplexPoints (U h₀ h₁ hA hdet D hD))) (Ω h₀ h₁ hA hdet D hD)

private abbrev β := additiveHolomorphicBettiIso (T h₀ h₁ hA hdet D hD) (F h₀ h₁ hA hdet D hD) 5
private abbrev regularResidue := witnessCompactStrictResidueRegularBetti h₀ h₁ hA hdet D hD hForm

def witnessCompactLiftOriginalPoleReadout (w : W h₀ h₁ hA hdet D hD hForm) :=
  Functor.singularCohomologyPullback C (witnessOriginalFullToCommonTopHom h₀ h₁ hA hdet D hD) 5
    ((β h₀ h₁ hA hdet D hD).hom (witnessRelaxedOpenHypercohomology h₀ h₁ hA hdet D hD hForm
      (b h₀ h₁ hA hdet D hD hForm)
      ((H (Y h₀ h₁ hA hdet D hD) 5).map (t h₀ h₁ hA hdet D hD hForm) w)))

def witnessCompactLiftOriginalResidueReadout (w : W h₀ h₁ hA hdet D hD hForm) :=
  regularResidue h₀ h₁ hA hdet D hD hForm
    ((H (Y h₀ h₁ hA hdet D hD) 5).map (R h₀ h₁ hA hdet D hD hForm).g w)

theorem witnessStrictLift_residue_and_pole_Betti
    (hTop : witnessRelaxedDegreeFiveReadout h₀ h₁ hA hdet D hD hForm (b h₀ h₁ hA hdet D hD hForm))
    (a : algebraicTruncatedCohomology (V h₀ h₁ hA hdet D hD hForm).toOver 4 3) :
    ∃ (w : W h₀ h₁ hA hdet D hD hForm) (v : WitnessPoleHypercohomology5),
      regularResidue h₀ h₁ hA hdet D hD hForm
        ((H (Y h₀ h₁ hA hdet D hD) 5).map (R h₀ h₁ hA hdet D hD hForm).g w) =
        schemeBettiMap C 4 (witnessOriginalRegularInStrict h₀ h₁ hA hdet D hD)
          (projectiveTruncationBettiClass (V h₀ h₁ hA hdet D hD hForm) 4 3 a) ∧
      Functor.singularCohomologyPullback C (witnessOriginalFullToCommonTopHom h₀ h₁ hA hdet D hD) 5
        ((β h₀ h₁ hA hdet D hD).hom (witnessRelaxedOpenHypercohomology h₀ h₁ hA hdet D hD hForm
          (b h₀ h₁ hA hdet D hD hForm)
          ((H (Y h₀ h₁ hA hdet D hD) 5).map (t h₀ h₁ hA hdet D hD hForm) w))) =
        Functor.singularCohomologyPullback C j 5 (ambientPoleToComplementBetti v) := by
  let z := witnessStrictAlgebraicF3LogClass h₀ h₁ hA hdet D hD hForm a
  obtain ⟨w,s,hw,hs⟩ := witnessStrictLogF3_globalPole_Betti h₀ h₁ hA hdet D hD hForm
    (b h₀ h₁ hA hdet D hD hForm) hTop z
  let v := witnessPoleHypercohomologyForm.symm
    (witnessRelaxedFiveGlobalAnalyticPole h₀ h₁ hA hdet D hD hForm (J h₀ h₁ hA hdet D hD hForm) s)
  exact ⟨w,v,witnessCompactStrictResidueRegularBetti_algebraicTruncation h₀ h₁ hA hdet D hD hForm a w hw,
    witnessOriginalFullPoleBetti_of_commonReadout h₀ h₁ hA hdet D hD _ _ hs⟩

#print axioms witnessStrictLift_residue_and_pole_Betti

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
