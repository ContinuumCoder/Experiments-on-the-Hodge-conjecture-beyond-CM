import MumfordUpstream.GaussianMarkedCubicSmooth
import MumfordUpstream.GaussianSquareParameterEtale

/-! Smoothness and reducedness of the precise marked cubic after the
native root-parameter base change. -/

namespace MumfordUpstream.GaussianCompactCubicChart

open AlgebraicGeometry CategoryTheory Limits Mumford.Cubic
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (p : IncidenceIndex → ℂ)

private abbrev U := MarkedAlgebraicCubicChartRing p

/-- The complex structure map on the actual base-changed cubic open. -/
def markedBaseChangedCubicChartComplexBase : markedBaseChangedCubicChart p ⟶ Spec (.of ℂ) :=
  pullback.fst (markedAlgebraicCubicChartOpen p ≫ algebraicCubicChartParameter p).left
    squareRootParameterToCubic ≫ (affineSchemeOver ℂ (U p)).hom

theorem markedBaseChangedCubicChart_smooth (hp : Function.Injective p) :
    Smooth (markedBaseChangedCubicChartComplexBase p) := by
  let f := (markedAlgebraicCubicChartOpen p ≫ algebraicCubicChartParameter p).left
  have he : Etale (pullback.fst f squareRootParameterToCubic) :=
    Etale.etale_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback f squareRootParameterToCubic).flip squareRootParameterToCubic_etale
  let : Etale (pullback.fst f squareRootParameterToCubic) := he
  exact MorphismProperty.comp_mem @Smooth (pullback.fst f squareRootParameterToCubic)
    (affineSchemeOver ℂ (U p)).hom inferInstance (markedCubicChart_smooth p hp)

theorem markedBaseChangedCubicChart_reduced (hp : Function.Injective p) :
    AlgebraicGeometry.IsReduced (markedBaseChangedCubicChart p) :=
  @OAI.ArithmeticGeometry.OrdinaryLocus.Openness.SmoothReduced.Construction.isReduced_smooth_over_field
    ℂ _ _ (markedBaseChangedCubicChartComplexBase p) (markedBaseChangedCubicChart_smooth p hp)

#print axioms markedBaseChangedCubicChart_smooth
#print axioms markedBaseChangedCubicChart_reduced

end

end MumfordUpstream.GaussianCompactCubicChart
