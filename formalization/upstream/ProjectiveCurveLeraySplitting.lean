import MumfordUpstream.GaussianMarkedRestrictedFamily

/-! The ordinary truncation splitting provided by the decomposition
theorem for a projective morphism to a smooth curve. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory AlgebraicGeometry
open Mumford.Betti Mumford.Cubic
open Mumford.CurveDerivedPushforward Mumford.DeligneIntersectionComplex
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

private abbrev B := schemeComplexPointsFunctor.obj compactPeriodParameterLine
local instance : HasDerivedCategory (RationalSheaves B) := HasDerivedCategory.standard _
private abbrev t := DerivedCategory.Plus.TStructure.t (C := RationalSheaves B)

/-- Over a smooth curve the perverse summands of the decomposition
theorem have only one nonzero ordinary cohomology sheaf. The ordinary
truncation inclusion at degree four consequently has a retraction. -/
def ProjectiveCurveDecompositionOrdinaryTruncation : Prop :=
  ∀ (X : Variety) (f : X.toOver ⟶ compactPeriodParameterLine),
    let F := directImageConstant (schemeComplexPointsFunctor.map f)
    ∃ r : F ⟶ (t.truncLE 4).obj F, (t.truncLEι 4).app F ≫ r = 𝟙 _

theorem gaussianCompactLerayTruncation_retracts (decomp : ProjectiveCurveDecompositionOrdinaryTruncation)
    {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) :
    let F := directImageConstant (gaussianAnalyticParameter Y)
    ∃ r : F ⟶ (t.truncLE 4).obj F, (t.truncLEι 4).app F ≫ r = 𝟙 _ :=
  decomp Y.W Y.parameter

#print axioms gaussianCompactLerayTruncation_retracts

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
