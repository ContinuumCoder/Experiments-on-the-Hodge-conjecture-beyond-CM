import MumfordUpstream.CubicFamilyOrientation
import MumfordUpstream.LogarithmicEquationThom
import OAI.Analysis.DifferentialForms.Manifold.Holomorphic

/-! The local residue normalization for the literal equations of the
moving projective cubic. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace
open Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicDivisorLocalOrientation MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.LogarithmicMeridian
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev M := WindingResidue.Constructions.ExponentialCocycle.windingNormalCoefficient

theorem cubicNormalLineOrientation_eq_meridianNormalClass :
    normalLineOrientation = WindingResidue.Constructions.ExponentialCocycle.planeNormalClass := rfl

/-- The open in the given cubic chart where its defining function is invertible. -/
def movingCubicChartComplement (q : CubicPlaneParameter) (a : AmbientChartIndex) :
    Opens (ambientChartOpen a) :=
  (Opens.map (ambientChartOpen a).inclusion').obj (cubicFamilyComplement q)

private abbrev U := movingCubicChartComplement
private abbrev h := cubicFamilyEquationOnOpen
private abbrev hU (q : CubicPlaneParameter) (a : AmbientChartIndex) :=
  cubicFamilyEquationOnOpen_mapsTo q a

private theorem equationOnChart_contMDiff (q : CubicPlaneParameter) (a : AmbientChartIndex) :
    ContMDiff 𝓘(ℂ,AmbientModel) 𝓘(ℂ,ℂ) ∞ (h q a) := by
  have ha : ambientAnalyticChart a ∈ atlas AmbientModel CompactAmbient := ⟨a,rfl⟩
  have hc := contMDiffOn_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I := 𝓘(ℂ, AmbientModel)) (n := ∞) ha)
  have hz : ContMDiff 𝓘(ℂ, AmbientModel) 𝓘(ℂ, AmbientModel) ∞
      (fun x : ambientChartOpen a => ambientAnalyticChart a x.val) :=
    hc.comp_contMDiff contMDiff_subtype_val (fun x => x.property)
  exact (cubicAnalyticEquation_contDiff (coefficients q.rows q.2) a ∞).contMDiff.comp hz

theorem movingCubicChartLogarithmicEquation_smooth (q : CubicPlaneParameter) (a : AmbientChartIndex) :
    ContMDiff 𝓘(ℝ,AmbientModel) 𝓘(ℝ,ℂ) ∞ (logarithmicEquationRestriction (h q a) (U q a) (hU q a)) := by
  apply Holomorphic.contMDiff_real_of_complex
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (equationOnChart_contMDiff q a).comp contMDiff_subtype_val

/-- The actual normalized logarithmic differential in each moving cubic chart
maps to the normal orientation already used in the supported Deligne comparison. -/
theorem movingCubicChartLogarithmicEquation_boundary (q : CubicPlaneParameter) (a : AmbientChartIndex) :
    ∃ u : Basic.singularCohomology Q (TopCat.of (U q a)) 1,
      RationalComplex.rationalToComplexCohomology (TopCat.of (U q a)) 1 u =
        smoothClosedFormBettiClass 1 (ClosedPullback.manifoldClosedFormsPullback
          (logarithmicEquationRestriction (h q a) (U q a) (hU q a))
          (movingCubicChartLogarithmicEquation_smooth q a) 1 normalizedLogarithmicForm) ∧
      relativeCohomologyConnecting Q (TopCat.of (ambientChartOpen a))
          (U q a : Set (ambientChartOpen a)) 1 u =
        (-M) • cubicFamilyLocalNormalClass q a := by
  obtain ⟨u,hu,hb⟩ := normalizedLogarithmicEquation_has_Thom_boundary
    (h q a) (U q a) (hU q a) (movingCubicChartLogarithmicEquation_smooth q a)
  refine ⟨u,hu,hb.trans ?_⟩
  rw [← cubicNormalLineOrientation_eq_meridianNormalClass]
  rfl

#print axioms cubicNormalLineOrientation_eq_meridianNormalClass
#print axioms movingCubicChartLogarithmicEquation_boundary

end
end MumfordUpstream.CubicAmbientTopology
