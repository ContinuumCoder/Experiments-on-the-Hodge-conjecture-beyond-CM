import MumfordUpstream.CyclicPeriodUnbranchedComplexPoints
import MumfordUpstream.CyclicPeriodUnbranchedDeck
import Mumford.CyclicPeriodGeometricCharacter

/-! # The scalar deck transformation on the native period cover -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Polynomial CategoryTheory Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private abbrev A := UnbranchedCoverRing
private abbrev R := UnbranchedBaseRing

/-- The scalar action on the localized coordinate ring induces exactly
the rotation used on the paths in the period calculation. -/
theorem unbranchedAffinePoint_deck (b : CoverType) (p : IncidenceIndex → ℂ)
    (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1) (x : affineComplexPoints (A b p)) :
    unbranchedCoverAffineHomeomorph b p (x.comp ((unbranchedDeck b p ζ hζ).restrictScalars ℂ)) =
      rotateCoverPoint b p ζ hζ (unbranchedCoverAffineHomeomorph b p x) := by
  let g := unbranchedDeck b p ζ hζ
  let t := algebraMap ℂ[X] (R b p) X
  let y := unbranchedCoveringCoordinate b p
  apply Subtype.ext
  apply Prod.ext
  · change x (g (AdjoinRoot.of (unbranchedEquation b p) t)) = x (AdjoinRoot.of (unbranchedEquation b p) t)
    exact congrArg (fun z : A b p => x z) (g.commutes t)
  · change x (g y) = ζ * x y
    rw [unbranchedDeck_root, map_mul, x.commutes]
    rfl

/-- On actual complex scheme points the affine scheme deck map acts as
the same rotation, with the original direction of the scalar. -/
theorem unbranchedSchemePoint_deck (b : CoverType) (p : IncidenceIndex → ℂ)
    (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1) (z : schemeComplexPoints (affineSchemeOver ℂ (A b p))) :
    let e := affineAlgHomOverSpecEquiv ℂ (A b p) (A b p) ((unbranchedDeck b p ζ hζ).restrictScalars ℂ)
    unbranchedCoverSchemeHomeomorph b p (schemeComplexPoints.map e z) =
      rotateCoverPoint b p ζ hζ (unbranchedCoverSchemeHomeomorph b p z) := by
  let g := (unbranchedDeck b p ζ hζ).restrictScalars ℂ
  let e := affineAlgHomOverSpecEquiv ℂ (A b p) (A b p) g
  let F := affineSchemePointEquiv (A b p)
  let x := F.symm z
  have hx : F x = z := F.apply_symm_apply z
  have h := affineSchemePointEquiv_comap g x
  change F (x.comp g) = F x ≫ e at h
  rw [hx] at h
  change unbranchedCoverAffineHomeomorph b p (F.symm (z ≫ e)) =
    rotateCoverPoint b p ζ hζ (unbranchedCoverAffineHomeomorph b p x)
  rw [← h, Equiv.symm_apply_apply]
  exact unbranchedAffinePoint_deck b p ζ hζ x

#print axioms unbranchedSchemePoint_deck

end

end MumfordUpstream.CyclicPeriodCompactCurve
