import MumfordUpstream.CubicWitnessOrdinaryToAnalyticCommonOpen
import MumfordUpstream.CubicWitnessRelaxedDerivedBetti

/-! The ordinary map on the actual common open sends the native
analytic coefficient to its canonical global sheaf section. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicFormsModel AlgebraicExteriorModuleSheaf
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open CanonicalHolomorphicBettiRealization
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev U := witnessModificationComplementOver h₀ h₁ hA hdet D hD
private abbrev W := Open.AffineIsoEvaluation.analyticOpen (U h₀ h₁ hA hdet D hD) ⊤
private abbrev T := TopCat.of (↥(W h₀ h₁ hA hdet D hD))
private abbrev F := RegularSmoothness.NativeModel (U h₀ h₁ hA hdet D hD)

local instance witnessOpenSectionMetrizable : MetrizableSpace (T h₀ h₁ hA hdet D hD) := by
  let : MetrizableSpace CubicAmbientTopology.CompactAmbient := CubicAmbientSeparation.compactAmbient_metrizableSpace
  let : MetrizableSpace (schemeComplexPoints witnessOriginalComplementOver) :=
    witnessOriginalComplementHomeomorph.symm.isEmbedding.metrizableSpace
  let p := witnessModificationComplementProjection h₀ h₁ hA hdet D hD
  let : IsIso p.left := inferInstanceAs (IsIso ((Over.forget _).map p))
  let : IsOpenImmersion p.left := inferInstance
  let : MetrizableSpace (schemeComplexPoints (U h₀ h₁ hA hdet D hD)) :=
    (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion p).isEmbedding.metrizableSpace
  exact Topology.IsEmbedding.subtypeVal.metrizableSpace

local instance witnessOpenSectionContractible : StronglyLocallyContractibleSpace (T h₀ h₁ hA hdet D hD) :=
  ChartLocalContractible.stronglyLocallyContractibleSpace_opens_of_chartedSpace
    (F h₀ h₁ hA hdet D hD) (TopCat.of (schemeComplexPoints (U h₀ h₁ hA hdet D hD))) (W h₀ h₁ hA hdet D hD)

abbrev witnessCommonAnalyticSectionValue (q : ℕ) :=
  (holomorphicSheafSections (T h₀ h₁ hA hdet D hD) (F h₀ h₁ hA hdet D hD)).f q

theorem witnessOpenAnalyticExteriorMap_top_value (q : ℕ)
    (s : Γ(exteriorModuleSheaf (U h₀ h₁ hA hdet D hD) q,⊤)) :
    (witnessOpenAnalyticExteriorMap h₀ h₁ hA hdet D hD q).hom.app (op ⊤) s =
      (holomorphicSheafSections (T h₀ h₁ hA hdet D hD) (F h₀ h₁ hA hdet D hD)).f q
        ((AnalytifiedForm.exteriorToHolomorphicModuleSheafMap (U h₀ h₁ hA hdet D hD) q).app ⊤ s) := by
  rw [holomorphicSheafSections_f_apply]
  exact witnessOpenAnalyticExteriorMap_top h₀ h₁ hA hdet D hD q s

#print axioms witnessOpenAnalyticExteriorMap_top_value

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
