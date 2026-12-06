import MumfordUpstream.CubicWitnessNativeCompactLogGlobal
import MumfordUpstream.CubicWitnessFullOriginalBetti

/-! The compact logarithmic class and its analytic restriction determine
the same Betti class on the original regular complement. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAmbientTopology CubicProjectiveTopology
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.AdditiveHolomorphicBettiReadout
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option maxRecDepth 14500

private abbrev V := TopCat.of (schemeComplexPoints witnessOriginalComplementOver)
private abbrev E := RegularSmoothness.NativeModel witnessOriginalComplementOver
local instance nativeOpenBettiFinite : FiniteDimensional ℝ E := by
  change FiniteDimensional ℝ (Fin _ → ℂ)
  infer_instance
local instance nativeOpenBettiMetrizable : MetrizableSpace V := by
  let : MetrizableSpace CompactAmbient := CubicAmbientSeparation.compactAmbient_metrizableSpace
  exact witnessOriginalComplementHomeomorph.symm.isEmbedding.metrizableSpace
local instance nativeOpenBettiContractible : StronglyLocallyContractibleSpace V :=
  ChartLocalContractible.stronglyLocallyContractibleSpace_of_chartedSpace E V

private abbrev β := (additiveHolomorphicBettiIso V E 5).hom

def witnessNativeRegularOpenBetti :=
  witnessRegularNativeLogOrdinaryHypercohomology ≫ β

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private theorem mapAt
    {X Y Z W : AddCommGrpCat.{0}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (v : Z ⟶ W)
    (e : f ≫ g = h) (x : X) :
    (g ≫ v) (f x) = v (h x) :=
  congrArg (fun u => v u) (ConcreteCategory.congr_hom e x)

private abbrev sourceOf {X Y : AddCommGrpCat.{0}} (_ : X ⟶ Y) := X

theorem witnessCompactRegularNativeLogHypercohomology_ordinary_Betti (w : sourceOf
    (witnessCompactRegularNativeLogHypercohomology h₀ h₁ hA hdet D hD hForm)) :
    witnessNativeRegularOpenBetti
      (witnessCompactRegularNativeLogHypercohomology h₀ h₁ hA hdet D hD hForm w) =
    witnessStrictFullOriginalBettiReadout h₀ h₁ hA hdet D hD hForm w :=
  mapAt β (witnessCompactRegularNativeLogHypercohomology_ordinary h₀ h₁ hA hdet D hD hForm) w

#print axioms witnessNativeRegularOpenBetti
#print axioms witnessCompactRegularNativeLogHypercohomology_ordinary_Betti

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
