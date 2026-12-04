import MumfordUpstream.Mumford1969GaussianCompactSupportEndpoint
import MumfordUpstream.GaussianProjectiveTraceSupport

/-! Apply the cycle-detection projection to the marked restriction
corrections on each branch chosen by the period argument. -/

namespace Mumford.MumfordSquare

open Module
open OAI.AlgebraicGeometry.ComplexMultiplication OAI.AlgebraicGeometry.ComplexMultiplication.CM
open Mumford.Betti Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CyclicPeriodField
open Mumford.QuaternionHodgeStructure
open Mumford.Coniveau (ProjectiveBoundaryLocalizationDegreeFive)
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CubicAmbientTopology
open MumfordUpstream.GaussianWeierstrassGraphComparison MumfordUpstream.GaussianWeierstrassScheme
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private abbrev K := PrimitiveDeckField .gaussian

def GaussianBranchCorrections (restriction : PeriodBranchRestriction) : Prop :=
  ∀ t : CubicBranchParameter, Function.Injective t.points → restriction.certifies t →
    ∀ (Y : GaussianQuotientFamily t.points), Y.W.complexDimension = 5 →
      CompactSNCBoundary Y.W Y.openChart → ∃ g : ℂ[X], g ≠ 0 ∧ GaussianMarkedRestrictionCorrections Y g

variable {E : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [NumberField K] [NumberField.IsCMField K]
  [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ]
  [FiniteDimensional K E] [Algebra.IsSeparable K E]

theorem classicalGaussianSupports_of_projectiveMarkedCorrections
    (hE : finrank K E = 3) (m : MarkedPeriod E) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (restriction : PeriodBranchRestriction)
    (kunneth : OrthogonalDegreeOneCurveProjection) (vial : ClassicalDegreeFiveCurveGeneration)
    (resolve : EquivariantProjectiveLogResolutionForInvolution)
    (fibreResolutions : ClassicalProjectiveCurveFibreResolutions)
    (fano : SmoothQuarticDoubleSolidModel) (ghs : RationalConnectivityFromAffineGeneralFibres)
    (BS : RationalConnectivityConiveauThree) (moving : GeometricConiveauPullback)
    (localization : ProjectiveBoundaryLocalizationDegreeFive)
    (hCorr : GaussianBranchCorrections restriction) :
    ClassicalGaussianSupports m τ restriction := by
  apply classicalGaussianSupports_of_compactOddSupport hE m τ restriction kunneth vial
  intro c lambda x t hp ht
  obtain ⟨Y,⟨D⟩⟩ := exists_gaussianSNCQuotientFamily resolve t.points
  obtain ⟨G⟩ := exists_gaussianEquivariantTraceGraph t.points hp Y
  have hW : Y.W.complexDimension = 5 := by have h := G.quotientDimension; omega
  obtain ⟨g,hg,hC⟩ := hCorr t hp ht Y hW D
  exact ⟨Y,G,fun proj hAdj hRange => gaussianTrace_odd_le_of_projectiveBoundary Y hp G D
    fibreResolutions fano ghs BS moving localization g hg hC proj hAdj hRange⟩

#print axioms classicalGaussianSupports_of_projectiveMarkedCorrections

end
end Mumford.MumfordSquare
