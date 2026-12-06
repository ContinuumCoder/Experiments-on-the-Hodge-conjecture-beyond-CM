import MumfordUpstream.CubicWitnessRegularResidueBasis
import MumfordUpstream.CubicWitnessRegularLogAnalyticGeometry
import MumfordUpstream.CartierCrossingPrincipalChart
import MumfordUpstream.AnalyticOpenComplementChart
import MumfordUpstream.AffineRegularCartierChartGeometry

/-! Every point of the original regular divisor lies in a smooth
principal chart with auxiliary equation equal to one. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace KaehlerDifferential Module
open CubicAlgebraicAmbient Mumford.Cubic MumfordUpstream.AlgebraicExteriorModuleSheaf
open MumfordUpstream.AnalyticOpenModuleRestriction MumfordUpstream.AnalyticOpenComplementChart
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000

attribute [local instance] CartierCrossingSectionChart.finiteIndex CartierCrossingSectionChart.orderIndex
attribute [local instance] sectionAlgebra

private abbrev Y := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev i := witnessRegularDivisorInclusion.left
private abbrev s := witnessOriginalComplementInRegular

local instance regularResidueChartCoverNonempty : Nonempty Y.left := Nonempty.map i (inferInstance : Nonempty D.left)
local instance regularResidueChartCoverCompact : IsIntegral compactAmbientSchemeOver.left := cubicAmbientScheme_isIntegral
local instance regularResidueChartCoverAmbient : IsIntegral Y.left := isIntegral_of_isOpenImmersion witnessRegularAmbientInclusion.left
local instance regularResidueChartCoverDivisor : Smooth (i ≫ Y.hom) :=
  (Over.w witnessRegularDivisorInclusion).symm ▸ (inferInstance : Smooth D.hom)

abbrev WitnessRegularCartierCrossingChart := CartierCrossingSectionChart Y i (⊤ : Y.left.IdealSheafData)

private abbrev A (U : WitnessRegularCartierCrossingChart) := Γ(Y.left,U.U.1)

theorem exists_witnessRegularResidueAffineChart (x : schemeComplexPoints Y)
    (hx : x ∉ Set.range (schemeComplexPoints.map s)) :
    ∃ (U : WitnessRegularCartierCrossingChart) (p : schemeComplexPoints (affineComplexScheme (A U))),
      schemeComplexPoints.map U.ambientOpenMap p = x ∧ U.c.t = 1 ∧
      IsDomain (A U) ∧ Algebra.Smooth ℂ (A U) ∧
      IsDomain (hypersurfaceRing U.c.g) ∧ Algebra.Smooth ℂ (hypersurfaceRing U.c.g) := by
  rw [witnessOriginalComplementInRegular_range] at hx
  have hx' : x ∈ Set.range (schemeComplexPoints.map witnessRegularDivisorInclusion) :=
    Classical.not_not.mp hx
  obtain ⟨y,hy⟩ := hx'
  obtain ⟨U,hU,_,ht⟩ := witnessRegularCrossingSectionChart_unit_in ⊤ y.underlying (by simp)
  have hxU : x.underlying ∈ U.U.1 := by
    rw [← hy,schemeComplexPoints.underlying_map]
    exact hU
  have hxR : x.underlying ∈ Set.range U.ambientOpenMap.left := by
    change x.underlying ∈ Set.range U.U.2.fromSpec
    rwa [U.U.2.range_fromSpec]
  obtain ⟨p,hp⟩ := (mem_analyticOpenRange_iff U.ambientOpenMap x).mpr hxR
  obtain ⟨hDA,hSA,hDQ,hSQ⟩ := affineRegularCartierChart_ringGeometry i U.U y.underlying hU U.c.g U.g_principal
  exact ⟨U,p,hp,ht,hDA,hSA,hDQ,hSQ⟩

#print axioms exists_witnessRegularResidueAffineChart

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
