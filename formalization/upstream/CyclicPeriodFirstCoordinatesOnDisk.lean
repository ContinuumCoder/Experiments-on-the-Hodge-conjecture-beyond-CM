import MumfordUpstream.CyclicPeriodFiniteSectionEvaluation

/-! The original base parameter and covering coordinate as functions on the native finite range. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

local notation "X" => (compactPeriodOver b p hp)
local notation "F" => (periodFiniteChart b p hp)
local notation "U" => (PeriodFiniteChart.firstDifferentialOpen (periodFiniteChart b p hp) false)

/-- The original compact sheet point in its actual finite chart range. -/
abbrev compactPeriodFiniteRangeDiskPoint (D : UnbranchedAnalyticDisk b p) (t : ℂ) :
    Open.AffineIsoEvaluation.analyticOpen X U :=
  compactPeriodFiniteDiskPoint b p hp D t

theorem compactPeriodFiniteRangeDiskPoint_val (D : UnbranchedAnalyticDisk b p) (t : ℂ) :
    (compactPeriodFiniteRangeDiskPoint b p hp D t).val = compactPeriodDiskPoint b p hp D t :=
  compactPeriodFiniteDiskPoint_val b p hp D t

/-- The regular parameter section evaluates to the parameter of the original sheet. -/
theorem finiteSection_parameter_evaluate_on_disk (D : UnbranchedAnalyticDisk b p)
    {t : ℂ} (ht : t ∈ Metric.ball D.center D.radius) :
    Open.AffineIsoEvaluation.sectionEvaluationOn X U
        ((F).finiteToSection (finitePeriodParameter b p hp)) (compactPeriodFiniteRangeDiskPoint b p hp D t) = t := by
  change Open.AffineIsoEvaluation.sectionEvaluationOn X U _ (compactPeriodFiniteDiskPoint b p hp D t) = _
  rw [finiteSection_evaluate_on_disk, finitePeriodParameter_to_unbranched]
  exact congrArg Prod.fst (diskAffineEval_parameter_and_root b p D ht)

/-- The regular covering-coordinate section evaluates to the chosen original root. -/
theorem finiteSection_root_evaluate_on_disk (D : UnbranchedAnalyticDisk b p)
    {t : ℂ} (ht : t ∈ Metric.ball D.center D.radius) :
    Open.AffineIsoEvaluation.sectionEvaluationOn X U
        ((F).finiteToSection (finitePeriodRoot b p hp)) (compactPeriodFiniteRangeDiskPoint b p hp D t) = D.root t := by
  change Open.AffineIsoEvaluation.sectionEvaluationOn X U _ (compactPeriodFiniteDiskPoint b p hp D t) = _
  rw [finiteSection_evaluate_on_disk, finitePeriodRoot_to_unbranched]
  exact congrArg Prod.snd (diskAffineEval_parameter_and_root b p D ht)

#print axioms finiteSection_parameter_evaluate_on_disk
#print axioms finiteSection_root_evaluate_on_disk

end

end MumfordUpstream.CyclicPeriodCompactCurve
