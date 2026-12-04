import MumfordUpstream.CyclicEisensteinFiniteDifferentialRank
import Mumford.SmoothKaehlerFraction
import Mathlib.RingTheory.Localization.Integral

/-! The normalized opposite-character form freely generates the regular
differentials on the entire finite Eisenstein chart. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Algebra Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open Mumford.CyclicEisensteinAffineNormalization Mumford.CyclicEisensteinIntegralCoefficients
open Mumford.CyclicIntegralCharacterComponents
open scoped KaehlerDifferential

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable [Fact (Irreducible (coverPolynomial .eisenstein p))]

private abbrev R := ℂ[X]
private abbrev K := RatFunc ℂ
private abbrev A := EisensteinAffineRing p
private abbrev E := CurveField .eisenstein p
private abbrev φ := (eisensteinAffineToField p).restrictScalars ℂ
private abbrev β := eisensteinFiniteOppositeBaseForm p hp
private abbrev y := coveringCoordinate .eisenstein p
private abbrev e := curveDifferentialCoordinate .eisenstein p
private abbrev s := secondaryCoordinate p * (y p)^2

include hp in
private theorem eisensteinFiniteRing_toField_injective : Function.Injective (eisensteinAffineToField p) := by
  intro a b h
  apply (eisensteinAffineIntegralClosureEquiv p hp).injective
  apply Subtype.ext
  simpa only [eisensteinAffineIntegralClosureEquiv_apply_val] using h

include hp in
/-- Comparison to the genuine function field detects every regular
differential on the finite Eisenstein chart. -/
theorem eisensteinFiniteDifferential_toField_injective :
    Function.Injective (kaehlerChartPullback (φ p)) := by
  let : Algebra (A p) (E p) := (φ p).toRingHom.toAlgebra
  let : IsScalarTower ℂ (A p) (E p) := IsScalarTower.of_algebraMap_eq' (φ p).comp_algebraMap.symm
  let : FiniteDimensional K (E p) := Module.Finite.of_basis (characterBasis .eisenstein p)
  let : IsFractionRing (integralClosure R (E p)) (E p) :=
    integralClosure.isFractionRing_of_finite_extension K (E p)
  let : IsFractionRing (A p) (E p) :=
    IsFractionRing.of_ringEquiv_left (eisensteinAffineIntegralClosureEquiv p hp).toRingEquiv (by
      intro x
      rfl)
  let : IsDomain (A p) :=
    (eisensteinFiniteRing_toField_injective p hp).isDomain (eisensteinAffineToField p).toRingHom
  let : Algebra.Smooth ℂ (A p) := eisensteinAffineRing_smooth p hp
  exact Mumford.smooth_kaehler_map_fraction_injective ℂ (A p) (E p)

private theorem eisensteinFiniteGenerator_coordinate :
    s p * e p (kaehlerChartPullback (φ p) (β p hp)) = 1 := by
  let T := algebraMap R (E p)
  let P := firstBranchPolynomial (K := ℂ) p
  have hP : T P ≠ 0 := by
    dsimp only [T]
    rw [IsScalarTower.algebraMap_apply R K (E p)]
    exact (map_ne_zero_iff _ (algebraMap K (E p)).injective).mpr
      (RatFunc.algebraMap_ne_zero (firstBranchPolynomial_ne_zero p))
  have hy : φ p (chartY p) = y p := eisensteinAffineToField_y p
  have ht : KaehlerDifferential.D ℂ (E p) (φ p (chartT p)) = dt .eisenstein p := by
    change KaehlerDifferential.D ℂ (E p) ((eisensteinAffineToField p) (algebraMap R (A p) X)) = _
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R K (E p)]
    rfl
  have hP_map : φ p (algebraMap R (A p) P) = T P :=
    (eisensteinAffineToField p).commutes P
  have h := congrArg (kaehlerChartPullback (φ p)) (eisensteinFiniteOppositeBaseForm_mul_rootPower p hp)
  rw [kaehlerChartPullback_smul, kaehlerChartPullback_smul, map_pow, hy, hP_map,
    kaehlerChartPullback_D, ht] at h
  have he := congrArg (e p) h
  have he' : y p ^ 5 * e p (kaehlerChartPullback (φ p) (β p hp)) = T P := by
    simpa only [map_smul, smul_eq_mul, curveDifferentialCoordinate_dt, mul_one] using he
  have hrel : y p ^ 5 = T P * s p := by
    calc
      _ = y p ^ 3 * y p ^ 2 := by rw [← pow_add]
      _ = T P * s p := by
        rw [coveringCoordinate_cubed]
        exact mul_assoc _ _ _
  rw [hrel, mul_assoc] at he'
  exact mul_left_cancel₀ hP (he'.trans (mul_one (T P)).symm)

/-- Coefficient extraction for the actual rank-one module of Eisenstein
finite regular differentials, in its standard opposite-character generator. -/
def eisensteinFiniteDifferentialCoordinate : Ω[A p⁄ℂ] ≃ₗ[A p] A p := by
  let L : A p →ₗ[A p] Ω[A p⁄ℂ] := LinearMap.toSpanSingleton (A p) _ (β p hp)
  have hL (a : A p) : s p * e p (kaehlerChartPullback (φ p) (L a)) = eisensteinAffineToField p a := by
    change s p * e p (kaehlerChartPullback (φ p) (a • β p hp)) = _
    rw [kaehlerChartPullback_smul, map_smul]
    change s p * (eisensteinAffineToField p a * _) = _
    rw [mul_left_comm, eisensteinFiniteGenerator_coordinate p hp, mul_one]
  refine (LinearEquiv.ofBijective L ⟨?_, ?_⟩).symm
  · intro a b he
    exact eisensteinFiniteRing_toField_injective p hp ((hL a).symm.trans ((congrArg
      (fun ω => s p * e p (kaehlerChartPullback (φ p) ω)) he).trans (hL b)))
  · intro ω
    have hi : IsIntegral R (s p * e p (kaehlerChartPullback (φ p) ω)) :=
      eisensteinFiniteDifferential_scaledIntegral p hp ω
    let z : integralClosure R (E p) := ⟨_, hi⟩
    let a := (eisensteinAffineIntegralClosureEquiv p hp).symm z
    have ha : eisensteinAffineToField p a = s p * e p (kaehlerChartPullback (φ p) ω) := by
      rw [← eisensteinAffineIntegralClosureEquiv_apply_val p hp, AlgEquiv.apply_symm_apply]
    have hs : s p ≠ 0 := by
      intro he
      have hgen := eisensteinFiniteGenerator_coordinate p hp
      rw [he, zero_mul] at hgen
      exact zero_ne_one hgen
    exact ⟨a, (eisensteinFiniteDifferential_toField_injective p hp)
      ((e p).injective (mul_left_cancel₀ hs ((hL a).trans ha)))⟩

#print axioms eisensteinFiniteDifferential_toField_injective
#print axioms eisensteinFiniteDifferentialCoordinate

end

end MumfordUpstream.CyclicPeriodCompactCurve
