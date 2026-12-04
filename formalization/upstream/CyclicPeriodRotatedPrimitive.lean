import MumfordUpstream.CyclicPeriodAnalyticBettiRestriction
import MumfordUpstream.CyclicPeriodCompactCocycleEvaluation

/-! Exact deck rotation of local primitives on the chosen Kummer sheets. -/

namespace Mumford.CyclicPeriodField

open CategoryTheory Mumford.Cubic
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {b : CoverType} {p : IncidenceIndex → ℂ}

/-- The same base disk and the root of its rotated covering sheet. -/
def UnbranchedAnalyticDisk.deckRotated (D : UnbranchedAnalyticDisk b p) (ζ : ℂ)
    (hζ : ζ ^ b.coverDegree = 1) : UnbranchedAnalyticDisk b p where
  center := D.center
  radius := D.radius
  radius_pos := D.radius_pos
  root z := ζ * D.root z
  root_analytic z hz := analyticAt_const.mul (D.root_analytic z hz)
  avoids_branches := D.avoids_branches
  covering_eq z hz := by rw [mul_pow, hζ, one_mul, D.covering_eq z hz]

/-- Membership in a sheet carries over to the actual deck-rotated point. -/
theorem UnbranchedAnalyticDisk.deckRotate_mem_sheet (D : UnbranchedAnalyticDisk b p)
    (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1) {z : unbranchedCover b p} (hz : z ∈ D.sheet) :
    unbranchedPeriodRotate b p ζ hζ z ∈ (D.deckRotated ζ hζ).sheet := by
  change z.val.1 ∈ Metric.ball D.center D.radius ∧ ζ * z.val.2 = ζ * D.root z.val.1
  exact ⟨hz.1, congrArg (fun y => ζ * y) hz.2⟩

/-- Multiplying a primitive by the inverse character gives a primitive
of the differential on the actual rotated branch. -/
theorem UnbranchedAnalyticDisk.deckRotated_primitive (D : UnbranchedAnalyticDisk b p)
    (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1) (q F : ℂ → ℂ)
    (hF : ∀ z ∈ Metric.ball D.center D.radius, HasDerivAt F (q z / D.root z) z)
    (z : ℂ) (hz : z ∈ Metric.ball (D.deckRotated ζ hζ).center (D.deckRotated ζ hζ).radius) :
    HasDerivAt (fun w => ζ⁻¹ * F w) (q z / (D.deckRotated ζ hζ).root z) z := by
  change HasDerivAt (fun w => ζ⁻¹ * F w) (q z / (ζ * D.root z)) z
  rw [show q z / (ζ * D.root z) = ζ⁻¹ * (q z / D.root z) by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring]
  exact (hF z hz).const_mul ζ⁻¹

variable {X : TopCat.{0}} {R : Type} [CommRing R] [Module R ℂ]

/-- A cocycle with the primitive restriction property evaluates a rotated
path in one actual covering sheet by the inverse deck scalar. -/
theorem periodPathCocycleValue_deckRotate_of_primitive
    (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)
    (j : TopCat.of (unbranchedCover b p) ⟶ X)
    (c : Representatives.singularCocycles (ModuleCat.of R ℂ) X 1)
    (q : ℂ → ℂ) (hLocal : RestrictsToPeriodPrimitives j c q)
    (D : UnbranchedAnalyticDisk b p) (F : ℂ → ℂ)
    (hF : ∀ z ∈ Metric.ball D.center D.radius, HasDerivAt F (q z / D.root z) z)
    (γ : TopCat.I ⟶ TopCat.of (unbranchedCover b p)) (hγ : ∀ s : TopCat.I, γ s ∈ D.sheet) :
    periodPathCocycleValue j c (γ ≫ unbranchedPeriodRotate b p ζ hζ) =
      ζ⁻¹ * periodPathCocycleValue j c γ := by
  have hγ' (s : TopCat.I) :
      (γ ≫ unbranchedPeriodRotate b p ζ hζ) s ∈ (D.deckRotated ζ hζ).sheet :=
    D.deckRotate_mem_sheet ζ hζ (hγ s)
  have h := hLocal (D.deckRotated ζ hζ) (fun w => ζ⁻¹ * F w)
    (D.deckRotated_primitive ζ hζ q F hF) _ hγ'
  change periodPathCocycleValue j c (γ ≫ unbranchedPeriodRotate b p ζ hζ) =
    ζ⁻¹ * F (γ 1).val.1 - ζ⁻¹ * F (γ 0).val.1 at h
  rw [h, ← mul_sub, hLocal D F hF γ hγ]

#print axioms UnbranchedAnalyticDisk.deckRotated_primitive
#print axioms periodPathCocycleValue_deckRotate_of_primitive

end

end Mumford.CyclicPeriodField
