import MumfordUpstream.CyclicPeriodDimension
import MumfordUpstream.BettiPushforward

/-! The ordinary cup pairing of the native compact cyclic cover. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Products.CupCohomology

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev V := compactPeriodVariety b p hp
private abbrev X := schemePointSpace (V b p hp).toOver

/-- Evaluation in degree two on the complex orientation class. -/
def compactPeriodRationalTopTrace : (V b p hp).rationalCohomology 2 →ₗ[ℚ] ℚ :=
  (Evaluation.singularEvaluation (ModuleCat.of ℚ ℚ) (X b p hp) 2).flip
    (Mumford.Betti.rationalFundamental (V b p hp) 2 (by rw [compactPeriod_complexDimension]))

/-- Cup product followed by rational evaluation on the compact curve's
fundamental class. -/
def compactPeriodRationalCup : LinearMap.BilinForm ℚ ((V b p hp).rationalCohomology 1) :=
  (singularCohomologyCup (R := ℚ) (X b p hp) 1 1).compr₂ (compactPeriodRationalTopTrace b p hp)

/-- The cyclic-cover cup is the same oriented pairing used by the
geometric correspondence and product APIs. -/
theorem compactPeriodRationalCup_eq_pairing :
    compactPeriodRationalCup b p hp =
      Mumford.Betti.pairingLinear (V b p hp) 1 1
        (by rw [compactPeriod_complexDimension]) := by
  ext x y
  rw [Mumford.Betti.pairingLinear_apply, Mumford.Betti.pairing_eq_evaluate_cup]
  rfl

theorem compactPeriodRationalCup_swap (x y : (V b p hp).rationalCohomology 1) :
    compactPeriodRationalCup b p hp x y = -compactPeriodRationalCup b p hp y x := by
  let h : 1 + 1 = 2 * (V b p hp).complexDimension := by rw [compactPeriod_complexDimension]
  rw [compactPeriodRationalCup_eq_pairing, Mumford.Betti.pairingLinear_apply,
    Mumford.Betti.pairingLinear_apply]
  simpa using Mumford.Betti.pairing_middle_graded_comm (V b p hp) 1 h x y

#print axioms compactPeriodRationalCup_eq_pairing
#print axioms compactPeriodRationalCup_swap

end

end MumfordUpstream.CyclicPeriodCompactCurve
