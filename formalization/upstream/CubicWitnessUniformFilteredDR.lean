import MumfordUpstream.FilteredHolomorphicBettiRealization
import MumfordUpstream.CubicWitnessNativeFilteredTerms
import MumfordUpstream.CubicWitnessUniformCdm

/-! The uniformly realized Hodge-module de Rham comparison applies
on the compact witness through its actual filtered complexes,
ordinary Betti realization and global pole representatives. -/

namespace MumfordUpstream.FilteredHolomorphicBettiRealization

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicAlgebraicDivisorGlobal MumfordUpstream.GaussianCompactCubicChart
open MumfordUpstream.IsolatedHypersurfaceBettiSupport
open MumfordUpstream.SaitoAlgebraicBettiLocalization MumfordUpstream.MarkedWhitneyHypersurfaceFamily
open MumfordUpstream.SaitoProjectiveAnalyticIHVariation
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

private abbrev Compl := (Opens.toTopCat ambientTop).obj ambientComplement
local instance witnessLocalReadoutCharts : ChartedSpace AmbientModel Compl :=
  inferInstanceAs (ChartedSpace AmbientModel (↥ambientComplement))
local instance witnessLocalReadoutManifold : IsManifold 𝓘(ℂ, AmbientModel) ∞ Compl :=
  inferInstanceAs (IsManifold 𝓘(ℂ, AmbientModel) ∞ (↥ambientComplement))

/-- The chosen fourth Hodge piece at the actual compact witness. -/
abbrev witnessFourthDeRhamModel (D : LocalizedHodgeModuleDeRhamReadout) :
    FilteredPresentation ambientTop ambientComplement AmbientModel :=
  @D ambientTop ambientComplement compactWitnessAlgebraicPair
    compactWitnessAlgebraicPair_smoothProjectiveHypersurface 4 AmbientModel _ _ _ _

/-- A sheaf-cochain realization of the fourth localized de Rham term.
Its map realizes the Hodge-ideal terms in the ordinary comparison.
The relation is at the level of complexes before taking sections. -/
structure WitnessFourthDeRhamRealization
    (F : FilteredPresentation ambientTop ambientComplement AmbientModel) where
  terms : WitnessHodgeIdealTerms
  comparison : F.comparison = (compactWitnessFilteredPresentation terms).comparison
  cochainMap : F.term ⟶ terms.filteredComplex
  inclusion : cochainMap ≫ (compactWitnessFilteredPresentation terms).inclusion = F.inclusion

def compactWitnessFourthDeRhamRealizationOfChosenTerms
    (A : WitnessHodgeIdealTerms) :
    WitnessFourthDeRhamRealization (compactWitnessFilteredPresentation A) where
  terms := A
  comparison := rfl
  cochainMap := 𝟙 _
  inclusion := Category.id_comp _

/-- The actual native pole model has the specified cochain and
ordinary comparison data. -/
def compactWitnessNativeFourthDeRhamRealization :
    WitnessFourthDeRhamRealization
      (compactWitnessFilteredPresentation compactWitnessNativeFilteredTerms) :=
  compactWitnessFourthDeRhamRealizationOfChosenTerms compactWitnessNativeFilteredTerms

/-- The uniform Hodge comparison on the witness factors through its
literal holomorphic Hodge-ideal complex. -/
theorem compactWitness_onComplement_le_filteredBettiRange
    (L : HodgeFiltrationReadout) (D : LocalizedHodgeModuleDeRhamReadout)
    (hDR : HodgeFilteredDeRhamComparison L D)
    (F : WitnessFourthDeRhamRealization (witnessFourthDeRhamModel D)) :
    L.onComplement compactWitnessAlgebraicPair 5 4 ≤ F.terms.filteredBettiMap.hom.range := by
  have h₀ : L.onComplement compactWitnessAlgebraicPair 5 4 =
      ((witnessFourthDeRhamModel D).bettiMap ambientTop ambientComplement 5).hom.range :=
    hDR compactWitnessAlgebraicPair compactWitnessAlgebraicPair_smoothProjectiveHypersurface
      (E := AmbientModel) 5 4
  have h₁ := FilteredPresentation.bettiMap_factor ambientTop ambientComplement (witnessFourthDeRhamModel D)
    (compactWitnessFilteredPresentation F.terms) 5 F.cochainMap F.comparison F.inclusion
  rw [h₀, h₁, compactWitnessFilteredPresentation_bettiMap]
  rintro x ⟨y, rfl⟩
  exact ⟨_, rfl⟩

/-- The inclusion into holomorphic complement cohomology and the
degree-five pole-Čech reduction represent the same relative Betti
class with the ordinary localization sign. -/
theorem compactWitnessFilteredPresentation_globalPoleClass (A : WitnessHodgeIdealTerms)
    (a : (ambientHypercohomology 5).obj A.filteredComplex) :
    relativeCohomologyConnecting (ModuleCat.of ℂ ℂ) ambientTop (ambientComplement : Set ambientTop) 5
      ((compactWitnessFilteredPresentation A).bettiMap ambientTop ambientComplement 5 a) =
    witnessGlobalDoublePoleClass (witnessPoleHypercohomologyForm
      ((ambientHypercohomology 5).map A.toNativeComplex a)) := by
  rw [compactWitnessFilteredPresentation_bettiMap, A.filteredBettiMap_factors,
    witnessGlobalDoublePoleClass_of_hypercohomology]
  rfl

/-- The original Gaussian cofinite statement from the uniformly
realized filtered de Rham, localization, shifted-dual and variation
comparisons. -/
theorem exists_gaussianCofiniteCubicFibres_of_uniform_Hodge_comparisons
    (H : AbsoluteIntersectionHodgeReadout)
    (L : HodgeFiltrationReadout) (hL : LocalizationStrict L)
    (hCdm : ShiftedDualHodgeSupport H L) (D : LocalizedHodgeModuleDeRhamReadout)
    (hDR : HodgeFilteredDeRhamComparison L D)
    (F : WitnessFourthDeRhamRealization (witnessFourthDeRhamModel D))
    (e : EyralOkaIsolatedNewtonWhitneyB)
    (saito : SaitoAnalyticProjectiveIHDirectImage H) :
    ∃ r : PeriodBranchRestriction, ∀ t : CubicBranchParameter, r.certifies t →
      ∃ bad : Set ℂ, bad.Finite ∧ ∀ c ∉ bad,
        let q := gaussianCubicParameter t.points c
        c ≠ 0 ∧ Function.Injective t.points ∧ q ∈ certifiedCubicPlaneParameters ∧
        cubicProjectiveJacobianLocus (cubicCoefficientsAt t.points (c ^ 2)) =
          Set.range (movingSectionAmbientPoint q.rows q.2) ∧
        IsIntegral (cubicDivisorScheme (cubicCoefficientsAt t.points (c ^ 2))) ∧
        ∀ x : cubicFamilyIntersectionCohomology q 4, cubicFamilyIH4Sign q x = -x →
          x ∈ (cubicFamilyHodgeOfSaito H q).hodgeClasses 2 :=
  exists_gaussianCofiniteCubicFibres_of_classical_support H L hL hCdm F.terms
    (compactWitness_onComplement_le_filteredBettiRange L D hDR F) e saito

#print axioms compactWitness_onComplement_le_filteredBettiRange
#print axioms compactWitnessFilteredPresentation_globalPoleClass
#print axioms exists_gaussianCofiniteCubicFibres_of_uniform_Hodge_comparisons

end
end MumfordUpstream.FilteredHolomorphicBettiRealization
