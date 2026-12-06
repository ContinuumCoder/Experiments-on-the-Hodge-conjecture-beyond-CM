import MumfordUpstream.CartierCrossingResidueExact
import MumfordUpstream.AffineCartierClosedChartGeometry
import MumfordUpstream.OrdinaryExteriorFromSpecSections
import MumfordUpstream.AffinePrincipalNormalChartBasis

/-! The actual affine ambient chart and its principal quotient over
the regular Cartier immersion. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits KaehlerDifferential Module
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

attribute [local instance] CartierCrossingSectionChart.finiteIndex CartierCrossingSectionChart.orderIndex
attribute [local instance] sectionAlgebra

variable {Y : Over complexBase} [Smooth Y.hom] {D : Scheme.{0}}
  {i : D ⟶ Y.left} [IsClosedImmersion i] {E : Y.left.IdealSheafData}
  (U : CartierCrossingSectionChart Y i E)

private abbrev A := Γ(Y.left,U.U.1)

/-- Discard the auxiliary equation while retaining the affine chart and
the normal equation of the smooth Cartier divisor. -/
abbrev CartierCrossingSectionChart.principalChart : AffineLogDifferentialChart Y i.ker := by
  letI : Module.Free (A U) Ω[(A U)⁄ℂ] := Module.Free.of_basis U.c.frame
  letI : Module.Finite (A U) Ω[(A U)⁄ℂ] := Module.Finite.of_basis U.c.frame
  exact affineLogChart_of_freeDifferentials Y i.ker U.U U.c.g U.c.normalRegular U.g_principal

abbrev CartierCrossingSectionChart.ambientOpenMap :
    affineComplexScheme (A U) ⟶ Y :=
  overAffineFromSpec Y U.U.2

/-- The affine closed quotient embeds into the original divisor. -/
def CartierCrossingSectionChart.closedOpenMap :
    affineComplexScheme (hypersurfaceRing U.c.g) ⟶ Over.mk (i ≫ Y.hom) :=
  Over.homMk (affineCartierDivisorOpen i U.U U.c.g U.g_principal)
    (affineCartierDivisorOpen_over i U.U U.c.g U.g_principal)

instance crossingClosedOpenMap_open : IsOpenImmersion U.closedOpenMap.left :=
  inferInstanceAs (IsOpenImmersion (affineCartierDivisorOpen i U.U U.c.g U.g_principal))

private def intoAmbient : Over.mk (i ≫ Y.hom) ⟶ Y := Over.homMk i

theorem CartierCrossingSectionChart.closedOpenMap_comm :
    affinePrincipalDivisorMap (A U) U.c.g ≫ U.ambientOpenMap =
      U.closedOpenMap ≫ intoAmbient (i := i) := by
  apply Over.OverMorphism.ext
  exact (affineCartierDivisorOpen_cartesian i U.U U.c.g U.g_principal).w

theorem CartierCrossingSectionChart.closedOpenMap_cartesian :
    IsPullback (affinePrincipalDivisorMap (A U) U.c.g).left U.closedOpenMap.left
      U.ambientOpenMap.left i :=
  affineCartierDivisorOpen_cartesian i U.U U.c.g U.g_principal

#print axioms CartierCrossingSectionChart.principalChart
#print axioms CartierCrossingSectionChart.closedOpenMap_comm
#print axioms CartierCrossingSectionChart.closedOpenMap_cartesian

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
