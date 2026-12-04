import MumfordUpstream.CyclicGaussianFiniteDifferentialRank
import Mumford.SmoothKaehlerFraction
import Mathlib.RingTheory.Localization.Integral

/-! The conventional opposite-character form is an affine differential
basis on the full Gaussian finite chart. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Algebra Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open Mumford.CyclicGaussianAffineNormalization Mumford.CyclicIntegralCharacterComponents
open scoped KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable [Fact (Irreducible (coverPolynomial .gaussian p))]

private abbrev R := ℂ[X]
private abbrev K := RatFunc ℂ
private abbrev A := GaussianAffineRing p
private abbrev E := CurveField .gaussian p
private abbrev φ := (affineToField p).restrictScalars ℂ
private abbrev β := gaussianFiniteCubeDenominatorForm p hp
private abbrev y := coveringCoordinate .gaussian p
private abbrev e := curveDifferentialCoordinate .gaussian p

include hp in
/-- Comparison to the actual generic field detects every finite Gaussian
regular differential. -/
theorem gaussianFiniteDifferential_toField_injective :
    Function.Injective (kaehlerChartPullback (φ p)) := by
  let : Algebra (A p) (E p) := (φ p).toRingHom.toAlgebra
  let : IsScalarTower ℂ (A p) (E p) := IsScalarTower.of_algebraMap_eq' (φ p).comp_algebraMap.symm
  let : FiniteDimensional K (E p) := Module.Finite.of_basis (characterBasis .gaussian p)
  let : IsFractionRing (integralClosure R (E p)) (E p) :=
    integralClosure.isFractionRing_of_finite_extension K (E p)
  let : IsFractionRing (A p) (E p) :=
    IsFractionRing.of_ringEquiv_left (gaussianAffineIntegralClosureEquiv p hp).toRingEquiv (by
      intro x
      rfl)
  let : IsDomain (A p) := (affineToField_injective p).isDomain (affineToField p).toRingHom
  let : Algebra.Smooth ℂ (A p) := gaussianAffineRing_smooth p hp
  exact Mumford.smooth_kaehler_map_fraction_injective ℂ (A p) (E p)

private theorem gaussianFiniteGenerator_coordinate :
    y p ^ 3 * e p (kaehlerChartPullback (φ p) (β p hp)) = 1 := by
  let ϕ := φ p
  have hr : ϕ (gaussianAffineCoveringCoordinate p) = y p := by
    change affineToField p (AdjoinRoot.root (gaussianAffinePolynomial p)) = AdjoinRoot.root _
    simp [affineToField, AdjoinRoot.mapAlgHom]
  have ht : KaehlerDifferential.D ℂ (E p) (ϕ (gaussianAffineParameter p)) = dt .gaussian p := by
    change KaehlerDifferential.D ℂ (E p) ((affineToField p) (algebraMap R (A p) X)) = _
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R K (E p)]
    rfl
  have h := congrArg (kaehlerChartPullback ϕ) (gaussianFiniteCubeDenominatorForm_mul_rootCube p hp)
  rw [kaehlerChartPullback_smul, kaehlerChartPullback_D, map_pow, hr, ht] at h
  have he := congrArg (e p) h
  simpa only [map_smul, smul_eq_mul, curveDifferentialCoordinate_dt] using he

/-- Every actual finite Gaussian differential is a unique scalar multiple
of the regular differential (dt/y³). -/
def gaussianFiniteDifferentialCoordinate : Ω[A p⁄ℂ] ≃ₗ[A p] A p := by
  let L : A p →ₗ[A p] Ω[A p⁄ℂ] := LinearMap.toSpanSingleton (A p) _ (β p hp)
  have hL (a : A p) : y p ^ 3 * e p (kaehlerChartPullback (φ p) (L a)) = affineToField p a := by
    change y p ^ 3 * e p (kaehlerChartPullback (φ p) (a • β p hp)) = _
    rw [kaehlerChartPullback_smul, map_smul]
    change y p ^ 3 * (affineToField p a * _) = _
    rw [mul_left_comm, gaussianFiniteGenerator_coordinate p hp, mul_one]
  refine (LinearEquiv.ofBijective L ⟨?_, ?_⟩).symm
  · intro a b he
    exact affineToField_injective p ((hL a).symm.trans ((congrArg
      (fun ω => y p ^ 3 * e p (kaehlerChartPullback (φ p) ω)) he).trans (hL b)))
  · intro ω
    obtain ⟨a, ha⟩ := gaussianFiniteDifferential_cubeCleared p ω
    refine ⟨a, (gaussianFiniteDifferential_toField_injective p hp)
      ((e p).injective ((mul_left_cancel₀ (pow_ne_zero _ (coveringCoordinate_ne_zero .gaussian p)))
      ((hL a).trans ha)))⟩

#print axioms gaussianFiniteDifferential_toField_injective
#print axioms gaussianFiniteDifferentialCoordinate

end

end MumfordUpstream.CyclicPeriodCompactCurve
