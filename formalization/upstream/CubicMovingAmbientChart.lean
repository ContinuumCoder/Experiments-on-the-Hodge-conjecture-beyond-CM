import MumfordUpstream.CubicAmbientSingularCoordinates
import MumfordUpstream.CubicNativeMovingIsolation
import MumfordUpstream.PolynomialRegularLevelChart

/-! The translated moving germ is the restriction of the closed global
cubic, in the finite ambient chart used for its pole maps. -/

namespace MumfordUpstream.CubicAmbientTopology

open MvPolynomial Set Filter Topology
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open Mumford.CubicDivisorTransition (CubicCoefficients)
open MumfordUpstream.CubicAnalyticJets
open OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.HolomorphicGerms.Constructions.Germs

noncomputable section

variable (P : PlaneRows ℂ) (lambdaValue : ℂ)

/-- Translate to the section in the actual smooth ambient chart. -/
def movingSectionChart (j : Fin 2) (x : Coordinates 5) : AmbientModel :=
  witnessAffineToAmbientModel (actualFramedCenter P lambdaValue j + x)

def movingSectionAmbientPoint (j : Fin 2) : CompactAmbient :=
  ambientChartParametrization finiteEChart (movingSectionChart P lambdaValue j 0)

theorem cubicAnalyticEquation_on_movingSectionChart (j : Fin 2) (x : Coordinates 5) :
    cubicAnalyticEquation (coefficients P lambdaValue) finiteEChart (movingSectionChart P lambdaValue j x) =
      eval x (unframedMovingEquation P lambdaValue j) := by
  rw [movingSectionChart, cubicAnalyticEquation_on_finiteEChart, unframedMovingEquation]
  dsimp only
  rw [Mumford.CubicDivisorTransition.map_finiteEquation]
  have h : ((coefficients P lambdaValue).map C).map (eval x) = coefficients P lambdaValue := by
    generalize coefficients P lambdaValue = A
    cases A
    simp [CubicCoefficients.map, Mumford.CubicDivisorTransition.LinearCoefficients.map]
  have hz : actualFramedCenter P lambdaValue j 4 = 0 := by fin_cases j <;> rfl
  simp [h, hz]

theorem unframedMovingChartGerm_is_actual (j : Fin 2) :
    (unframedMovingChartGerm P lambdaValue j).val =
      ((fun x : Coordinates 5 => cubicAnalyticEquation (coefficients P lambdaValue) finiteEChart
        (movingSectionChart P lambdaValue j x)) : Germ (𝓝 (0 : Coordinates 5)) ℂ) := by
  rw [unframedMovingChartGerm, polynomialGerm_germ]
  exact congrArg (fun f : Coordinates 5 → ℂ => (f : Germ (𝓝 (0 : Coordinates 5)) ℂ))
    (funext (cubicAnalyticEquation_on_movingSectionChart P lambdaValue j)).symm

theorem movingSectionChart_mem_cubic (j : Fin 2) (x : Coordinates 5) :
    ambientChartParametrization finiteEChart (movingSectionChart P lambdaValue j x) ∈
      cubicAnalyticLocus (coefficients P lambdaValue) ↔ eval x (unframedMovingEquation P lambdaValue j) = 0 := by
  rw [cubicAnalyticLocus_chart, cubicAnalyticEquation_on_movingSectionChart]

/-- The two sections are isolated singular points of the actual global
analytic cubic, as seen in their translated finite chart. -/
theorem movingSection_isolated_singularity
    (h₀ : P.entries 0 2 ≠ 0) (h₁ : P.entries 1 2 ≠ 0)
    (hA : (coefficients P lambdaValue).a5Base ≠ 0)
    (hdet : sectionChartEvaluation P lambdaValue h₀ h₁ hA sectionFrameDeterminant ≠ 0)
    (hOpen : NewtonFaceFamily.fieldPoint (framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet) ∈
      configurationNewtonFaces.principalOpen) (j : Fin 2) :
    ∀ᶠ x in 𝓝 (0 : Coordinates 5),
      (ambientChartParametrization finiteEChart (movingSectionChart P lambdaValue j x) ∈
        cubicAnalyticLocus (coefficients P lambdaValue) ∧
        fderiv ℂ (fun y => cubicAnalyticEquation (coefficients P lambdaValue) finiteEChart
          (movingSectionChart P lambdaValue j y)) x = 0) ↔ x = 0 := by
  obtain ⟨O,hO,hchar,-⟩ :=
    unframedMovingEquation_disjoint_section_neighborhoods P lambdaValue h₀ h₁ hA hdet hOpen
  filter_upwards [(hO j).1.mem_nhds (hO j).2] with x hx
  rw [movingSectionChart_mem_cubic, funext (cubicAnalyticEquation_on_movingSectionChart P lambdaValue j),
    fderiv_eval_eq_zero_iff]
  exact hchar j x hx

/-- Away from the section, an analytic local coordinate in its neighborhood
is the cubic equation itself. The zero set in the chart is a coordinate hyperplane. -/
theorem movingSection_regular_chart_off_origin
    (h₀ : P.entries 0 2 ≠ 0) (h₁ : P.entries 1 2 ≠ 0)
    (hA : (coefficients P lambdaValue).a5Base ≠ 0)
    (hdet : sectionChartEvaluation P lambdaValue h₀ h₁ hA sectionFrameDeterminant ≠ 0)
    (hOpen : NewtonFaceFamily.fieldPoint (framedConfigurationPoint P lambdaValue h₀ h₁ hA hdet) ∈
      configurationNewtonFaces.principalOpen) (j : Fin 2) :
    ∀ᶠ x in 𝓝 (0 : Coordinates 5), x ≠ 0 → ∃ i : Fin 5,
      ∃ V : OpenPartialHomeomorph (Coordinates 5) (Coordinates 5),
        x ∈ V.source ∧ AnalyticAt ℂ (V.symm : Coordinates 5 → Coordinates 5) (V x) ∧
        ∀ y, ambientChartParametrization finiteEChart (movingSectionChart P lambdaValue j y) ∈
          cubicAnalyticLocus (coefficients P lambdaValue) ↔ V y i = 0 := by
  filter_upwards [unframedMovingEquation_isolated_on_open P lambdaValue h₀ h₁ hA hdet hOpen j] with x hx
  intro hne
  have h : ¬ ∀ i, eval x (pderiv i (unframedMovingEquation P lambdaValue j)) = 0 := fun hall => hne (hx.mp hall)
  obtain ⟨i,hi⟩ := not_forall.mp h
  obtain ⟨V,hV,he,hInv⟩ := polynomial_regular_level_chart (unframedMovingEquation P lambdaValue j) x i hi
  exact ⟨i,V,hV,hInv,fun y => (movingSectionChart_mem_cubic P lambdaValue j y).trans (by rw [he y])⟩

#print axioms unframedMovingChartGerm_is_actual
#print axioms movingSectionChart_mem_cubic
#print axioms movingSection_isolated_singularity
#print axioms movingSection_regular_chart_off_origin

end

end MumfordUpstream.CubicAmbientTopology
