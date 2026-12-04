import MumfordUpstream.GaussianQuotientFamily
import MumfordUpstream.GaussianMarkedCompactBettiTrace

/-! A common graph for the original ordered product and a chosen
equivariant compactification of the Weierstrass family. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits
open Mumford.Cubic Mumford.Betti
open MumfordUpstream.GaussianAuxiliaryCurves MumfordUpstream.GaussianWeierstrassScheme
open MumfordUpstream.GaussianWeierstrassProjective MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase

structure MarkedQuotientTraceGraph {U V : CS} (P W : Variety)
    (jU : U ⟶ P.toOver) (jV : V ⟶ W.toOver) (quotient : U ⟶ V) where
  D : Variety
  toProduct : D.toOver ⟶ P.toOver
  toQuotient : D.toOver ⟶ W.toOver
  openChart : U ⟶ D.toOver
  productProper : IsProper toProduct.left
  quotientProper : IsProper toQuotient.left
  chartOpen : IsOpenImmersion openChart.left
  chartProduct : openChart ≫ toProduct = jU
  chartQuotient : openChart ≫ toQuotient = quotient ≫ jV
  productPullback : IsPullback (𝟙 U.left) openChart.left jU.left toProduct.left
  quotientPullback : IsPullback quotient.left openChart.left jV.left toQuotient.left
  quotientGenericPoint : toQuotient.left (genericPoint D.carrier) = genericPoint W.carrier
  quotientDegree : toQuotient.left.residueDegree (genericPoint D.carrier) = 1536
  graphDimension : 5 + 5 = 2 * D.complexDimension
  quotientDimension : 5 + 5 = 2 * W.complexDimension
  productDimension : 5 + 5 = 2 * P.complexDimension
  productPushPull : ∀ α : P.rationalCohomology 5,
    pushforward toProduct 5 5 5 graphDimension productDimension (pullback toProduct 5 α) = α

abbrev GaussianEquivariantTraceGraph (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (Y : GaussianQuotientFamily p) :=
  MarkedQuotientTraceGraph (gaussianCompactBettiProduct p hp) Y.W
    (gaussianCompactBettiOpen p hp) Y.openChart (gaussianWeierstrassOpenMap p)

theorem exists_gaussianEquivariantTraceGraph (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (Y : GaussianQuotientFamily p) : Nonempty (GaussianEquivariantTraceGraph p hp Y) := by
  obtain ⟨D,b,f,u,hb,hf,hu,hub,huf,hB,hF,hη,_,hdeg,hD,hW,hP,hPush,_⟩ :=
    exists_gaussianMarkedCompactBettiTrace_over p hp Y.W Y.model Y.openChart
      Y.modelProper Y.chartOpen Y.chartModel Y.modelPullback
  exact ⟨⟨D,b,f,u,hb,hf,hu,hub,huf,hB,hF,hη,hdeg,hD,hW,hP,hPush⟩⟩

def MarkedQuotientTraceGraph.trace {U V : CS} {P W : Variety}
    {jU : U ⟶ P.toOver} {jV : V ⟶ W.toOver} {quotient : U ⟶ V}
    (G : MarkedQuotientTraceGraph P W jU jV quotient) :
    W.rationalCohomology 5 →ₗ[ℚ] P.rationalCohomology 5 :=
  (pushforward G.toProduct 5 5 5 G.graphDimension G.productDimension).comp (pullback G.toQuotient 5)

#print axioms exists_gaussianEquivariantTraceGraph

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
