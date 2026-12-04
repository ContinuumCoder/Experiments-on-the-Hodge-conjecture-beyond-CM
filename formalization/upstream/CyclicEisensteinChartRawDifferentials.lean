import MumfordUpstream.CyclicEisensteinFiniteDifferentialBasis
import MumfordUpstream.CyclicGaussianChartRawDifferentials

/-! Every one-form section on either actual Eisenstein chart has a raw
representative in that chart's Kähler differential module. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Opposite Mumford.Cubic Mumford.CyclicPeriodField
open CubicProjectiveExteriorSections
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme
open scoped KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1350000

attribute [local instance] OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham.sectionAlgebra

/-- On either native Eisenstein chart, a one-form section comes from a
Kähler differential over the chart-range section algebra. -/
theorem eisensteinChartNativeOneForm_has_kaehlerRepresentative
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (i : Bool) :
    let X := compactPeriodOver .eisenstein p hp
    let F := periodFiniteChart .eisenstein p hp
    Function.Surjective (fun ω : Ω[F.sectionAlgebra i⁄ℂ] =>
      nativeExteriorSection X 1 (F.firstDifferentialOpen i)
        (periodChartOneForm .eisenstein p hp i ω)) := by
  let : Fact (Irreducible (coverPolynomial .eisenstein p)) := ⟨coverPolynomial_irreducible .eisenstein p hp⟩
  exact periodChartNativeOneForm_has_kaehlerRepresentative_of_finite_coordinate .eisenstein p hp
    (eisensteinFiniteDifferentialCoordinate p hp) i

#print axioms eisensteinChartNativeOneForm_has_kaehlerRepresentative

end

end MumfordUpstream.CyclicPeriodCompactCurve
