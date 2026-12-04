import MumfordUpstream.CyclicPeriodFirstHodgeForm
import MumfordUpstream.CyclicPeriodFirstFormUnbranched
import MumfordUpstream.CyclicPeriodScalarPullback

/-! The first closed form on the finite chart satisfies the original differential identity. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Comparison.Betti
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option quotPrecheck false

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

local notation "X" => (compactPeriodOver b p hp)
local notation "F" => (periodFiniteChart b p hp)
local notation "U" => ((F).firstDifferentialOpen false)
local notation "W" => (Open.AffineIsoEvaluation.analyticOpen X U)

local instance : IsIntegral (X).left := compactPeriodCurve_isIntegral b p hp
local instance : Smooth (X).hom := (F).structureSmooth

local notation "E" => (RegularSmoothness.NativeModel X)
local notation "M" => (ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints X)
local notation "eval" => (Open.AffineIsoEvaluation.sectionEvaluationOn X U)
local notation "evalSmooth" => (Open.SmoothEvaluation.sectionEvaluationOn_smooth X U)
local notation "y" => ((F).finiteToSection (finitePeriodRoot b p hp))
local notation "t" => ((F).finiteToSection (finitePeriodParameter b p hp))

attribute [local instance] Algebraic.Sheaves.sectionAlgebra

private theorem finiteRoot_smul_localFirst :
    y • periodLocalFirstDifferential p hp b false = KaehlerDifferential.D ℂ ((F).sectionAlgebra false) t := by
  rw [periodLocalFirstDifferential_finite, ← kaehlerChartPullback_smul,
    finitePeriodRoot_smul_first, kaehlerChartPullback_D]

/-- On the finite analytic open the actual global form satisfies
the differential identity `y · η = dt` under the native realization. -/
theorem compactPeriodFirstSmoothForm_mul_root (η : Algebra.SmoothManifoldForm E M 1)
    (hη : Algebra.SmoothManifoldForm.onOpen W η =
      Open.SmoothForms.openSmoothFormMap X U 1 (localFirstOneForm b p hp false)) :
    Algebra.SmoothManifoldForm.smulByFunction (eval y) (evalSmooth y)
      (Algebra.SmoothManifoldForm.pullback (Subtype.val : W → M)
        (contMDiff_subtype_val (I := 𝓘(ℝ, E)) (n := ∞)) η) =
    Smooth.CochainMap.smoothFormMap eval evalSmooth 1
      (KaehlerEquivalence.oneSymbol Γ((X).left, U) 1 t) := by
  rw [← IntrinsicOpenEquivalence.intrinsicOpenFormEquiv_onOpen, hη]
  change Algebra.SmoothManifoldForm.smulByFunction (eval y) (evalSmooth y)
    ((IntrinsicOpenEquivalence.intrinsicOpenFormEquiv E W 1)
      ((IntrinsicOpenEquivalence.intrinsicOpenFormEquiv E W 1).symm
        (Smooth.CochainMap.smoothFormMap eval evalSmooth 1 (localFirstOneForm b p hp false)))) = _
  rw [LinearEquiv.apply_symm_apply]
  refine (smoothRealization_kaehler_smul eval evalSmooth y
    (periodLocalFirstDifferential p hp b false)).symm.trans ?_
  apply congrArg (Smooth.CochainMap.smoothFormMap eval evalSmooth 1)
  have hK : y • periodLocalFirstDifferential p hp b false =
      KaehlerDifferential.D ℂ Γ((X).left, U) t := finiteRoot_smul_localFirst b p hp
  exact (congrArg (KaehlerEquivalence.kaehlerToOneForm Γ((X).left, U)) hK).trans
    (by simpa only [one_smul] using
      (KaehlerEquivalence.kaehlerToOneForm_smul_D Γ((X).left, U) 1 t))

#print axioms compactPeriodFirstSmoothForm_mul_root

end

end MumfordUpstream.CyclicPeriodCompactCurve
