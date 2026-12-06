import MumfordUpstream.AffineRegularCartierChartGeometry
import MumfordUpstream.AffineCartierComplementLift
import MumfordUpstream.CubicWitnessRegularComplementCharts
import MumfordUpstream.CubicWitnessRegularResidueBasis
import MumfordUpstream.AnalyticOpenComplementChart

/-! The Cartier divisor and its complement on the original regular
pair use the same geometry as the affine log charts. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Mumford.Cubic MumfordUpstream.AlgebraicExteriorModuleSheaf
open MumfordUpstream.AnalyticOpenComplementChart
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000

private abbrev Y := witnessRegularAmbientOver
private abbrev D := witnessOriginalRegularOver
private abbrev i := witnessRegularDivisorInclusion.left
private abbrev j := witnessOriginalComplementInRegular
private abbrev I := i.ker
private abbrev c := I.subschemeι

local instance localSectionComplex (W : Y.left.Opens) : Algebra ℂ Γ(Y.left,W) :=
  specSectionScalarAlgebra Y.hom W

/-- The Cartier embedding normalized by its ideal has the same range as
the original closed immersion. -/
theorem witnessRegularCartier_range : Set.range c = Set.range i := by
  rw [← c.isClosedEmbedding.isClosed_range.closure_eq,
    ← i.isClosedEmbedding.isClosed_range.closure_eq,
    ← Scheme.Hom.support_ker, ← Scheme.Hom.support_ker, Scheme.IdealSheafData.ker_subschemeι]

theorem witnessRegularCartier_complementRange : Set.range j.left = (Set.range c)ᶜ := by
  rw [witnessRegularCartier_range]
  exact witnessComplementScheme_range

theorem witnessRegularCartier_disjoint (x : I.subscheme) : c x ∉ j.left.opensRange := by
  change c x ∉ (j.left.opensRange : Set Y.left)
  rw [Scheme.Hom.coe_opensRange,witnessRegularCartier_complementRange]
  exact fun h => h (Set.mem_range_self x)

theorem witnessRegularCartier_isInvertible :
    Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule c) := by
  apply cartierIdealModule_isInvertible
  intro x
  obtain ⟨U,hU,g,hg,hI⟩ := witnessRegularDivisorInclusion_cartier x
  refine ⟨U,hU,g,hg,?_⟩
  rw [← Scheme.Hom.ker_apply c U, Scheme.IdealSheafData.ker_subschemeι, Scheme.Hom.ker_apply i U]
  exact hI

theorem exists_witnessRegularLocalNormalChart (x : schemeComplexPoints Y)
    (hx : x ∉ Set.range (schemeComplexPoints.map j)) :
    ∃ (U : AffineLogDifferentialChart Y I) (k : Fin U.frameSize) (z : D.left),
      i z ∈ U.U.1 ∧ x.underlying ∈ U.U.1 ∧
      KaehlerDifferential.D ℂ Γ(Y.left,U.U.1) U.t = U.frame k := by
  have hnot : x.underlying ∉ Set.range j.left := fun h =>
    hx ((mem_analyticOpenRange_iff j x).mpr h)
  rw [witnessComplementScheme_range] at hnot
  obtain ⟨z,hz⟩ := Classical.not_not.mp hnot
  obtain ⟨U,k,hU,hn⟩ := exists_witnessRegularNormalCartierChart z
  exact ⟨U,k,z,hU,hz ▸ hU,hn⟩

#print axioms witnessRegularCartier_disjoint
#print axioms witnessRegularCartier_isInvertible
#print axioms exists_witnessRegularLocalNormalChart

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
