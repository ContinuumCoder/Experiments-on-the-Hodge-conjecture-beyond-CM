import Mumford.CyclicPeriodUnbranchedNormalization
import MumfordUpstream.CyclicPeriodCompactDeck

/-! The scalar deck transformation is represented by the actual finite
étale Kummer algebra on the unbranched affine chart. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open scoped RatFunc

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable (b : CoverType) (p : IncidenceIndex → ℂ)

private abbrev B := UnbranchedBaseRing b p
private abbrev A := UnbranchedCoverRing b p
abbrev unbranchedCoveringCoordinate : A b p := AdjoinRoot.root (unbranchedEquation b p)

private theorem unbranchedCoveringCoordinate_pow : (unbranchedCoveringCoordinate b p)^b.coverDegree =
    algebraMap (B b p) (A b p) (unbranchedRadicand b p : B b p) := by
  have hh : AdjoinRoot.mk (unbranchedEquation b p) (unbranchedEquation b p) = 0 := AdjoinRoot.mk_self
  change AdjoinRoot.mk (unbranchedEquation b p) (X^b.coverDegree-C (unbranchedRadicand b p : B b p)) = 0 at hh
  rw [map_sub,map_pow,AdjoinRoot.mk_C] at hh
  exact sub_eq_zero.mp hh

/-- The affine deck transformation fixes the punctured base and
multiplies the adjoined root by the given scalar. -/
def unbranchedDeck (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) : A b p →ₐ[B b p] A b p :=
  AdjoinRoot.liftAlgHom (unbranchedEquation b p) (Algebra.ofId (B b p) (A b p))
    (algebraMap ℂ (A b p) ζ * unbranchedCoveringCoordinate b p) (by
      change eval₂ (algebraMap (B b p) (A b p)) _ (X^b.coverDegree-C (unbranchedRadicand b p : B b p)) = 0
      rw [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,mul_pow,←map_pow,hζ,map_one,one_mul,
        unbranchedCoveringCoordinate_pow,sub_self])

theorem unbranchedDeck_root (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) :
    unbranchedDeck b p ζ hζ (unbranchedCoveringCoordinate b p) =
      algebraMap ℂ (A b p) ζ * unbranchedCoveringCoordinate b p :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- On the original function field the affine map is the restriction
of the very same scalar deck transformation. -/
theorem unbranchedToPeriodField_deck (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) :
    (unbranchedToPeriodField b p).comp (unbranchedDeck b p ζ hζ) =
      ((compactPeriodDeckField b p ζ hζ).restrictScalars (B b p)).toAlgHom.comp
        (unbranchedToPeriodField b p) := by
  apply AdjoinRoot.algHom_ext
  change unbranchedToPeriodField b p (unbranchedDeck b p ζ hζ (unbranchedCoveringCoordinate b p)) =
    compactPeriodDeckField b p ζ hζ (unbranchedToPeriodField b p (unbranchedCoveringCoordinate b p))
  rw [unbranchedDeck_root,map_mul,unbranchedToPeriodField_root,compactPeriodDeckField_coveringCoordinate]
  congr 1
  rw [IsScalarTower.algebraMap_apply ℂ (B b p) (A b p),AlgHom.commutes,
    IsScalarTower.algebraMap_apply (B b p) (RatFunc ℂ) (CurveField b p),
    IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) (CurveField b p)]
  congr 1
  have h : algebraMap ℂ (B b p) ζ = algebraMap ℂ[X] (B b p) (C ζ) :=
    IsScalarTower.algebraMap_apply ℂ ℂ[X] (B b p) ζ
  rw [h,← IsScalarTower.algebraMap_apply ℂ[X] (B b p) (RatFunc ℂ),RatFunc.algebraMap_C,RatFunc.algebraMap_eq_C]

#print axioms unbranchedDeck_root
#print axioms unbranchedToPeriodField_deck

end

end MumfordUpstream.CyclicPeriodCompactCurve
