import Mumford.CyclicEisensteinIntegralCoefficients
import Mumford.CyclicIntegralCharacterComponents

/-! The normalized affine algebra of the degree-six period curve. -/

namespace Mumford.CyclicEisensteinAffineNormalization

open Polynomial Algebra Mumford.Cubic Mumford.CyclicPeriodField
open Mumford.CyclicEisensteinIntegralCoefficients Mumford.CyclicIntegralCharacterComponents

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable (p : IncidenceIndex → ℂ)

private abbrev R := ℂ[X]
private abbrev K := RatFunc ℂ
private abbrev E := CurveField .eisenstein p

variable [Fact (Irreducible (coverPolynomial .eisenstein p))]

private abbrev y : E p := coveringCoordinate .eisenstein p
private abbrev P : E p := algebraMap R (E p) (firstBranchPolynomial p)
private abbrev Q : E p := algebraMap R (E p) (lastBranchPolynomial p)

private theorem P_ne_zero : P p ≠ 0 := by
  change algebraMap R (E p) (firstBranchPolynomial p) ≠ 0
  rw [IsScalarTower.algebraMap_apply R K (E p)]
  exact (map_ne_zero_iff _ (algebraMap K (E p)).injective).mpr
    (RatFunc.algebraMap_ne_zero (firstBranchPolynomial_ne_zero p))

private theorem y_pow_six : (y p)^6 = (P p)^2 * Q p := by
  change coveringCoordinate .eisenstein p ^ CoverType.eisenstein.coverDegree = _
  rw [coveringCoordinate_pow, ← IsScalarTower.algebraMap_apply R K (E p)]
  simp only [coverBranchPolynomial, CoverType.firstExponent, map_mul, map_pow]

/-- The second coordinate is regular on the normalization, including at
the four points of exponent two. -/
def secondaryCoordinate : E p := (y p)^3 / P p

theorem secondaryCoordinate_sq : (secondaryCoordinate p)^2 = Q p := by
  rw [secondaryCoordinate, div_pow, ← pow_mul,
    show 3 * 2 = 6 from rfl, y_pow_six]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (P_ne_zero p))

theorem coveringCoordinate_cubed : (y p)^3 = P p * secondaryCoordinate p := by
  rw [secondaryCoordinate, mul_comm (P p), div_mul_cancel₀ _ (P_ne_zero p)]

private theorem primary_integral : IsIntegral R (y p) := by
  refine ⟨X^6 - C (coverBranchPolynomial .eisenstein p), monic_X_pow_sub_C _ (by decide), ?_⟩
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, y_pow_six]
  simp only [coverBranchPolynomial, CoverType.firstExponent, map_pow, map_mul, sub_self]

private theorem secondary_integral : IsIntegral R (secondaryCoordinate p) := by
  refine ⟨X^2 - C (lastBranchPolynomial p), monic_X_pow_sub_C _ (by decide), ?_⟩
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, secondaryCoordinate_sq]
  exact sub_self _

private theorem coefficient_integral_power (x : E p) (hx : IsIntegral R x) (i : Fin 6) :
    IsIntegral R ((characterBasis .eisenstein p).repr x i ^ 6 *
      (algebraMap R K (coverBranchPolynomial .eisenstein p)) ^ (i : ℕ)) := by
  let q := algebraMap R K (coverBranchPolynomial .eisenstein p)
  let c := (characterBasis .eisenstein p).repr x i
  let F := algebraMap K (E p)
  have hy : (y p)^6 = F q := coveringCoordinate_pow .eisenstein p
  have hp : ((y p)^(i : ℕ))^6 = (F q)^(i : ℕ) := by
    rw [← pow_mul, Nat.mul_comm (i : ℕ) 6, pow_mul, hy]
  have hc := (character_component_integral .eisenstein p i x hx).pow 6
  change IsIntegral R ((c • (y p)^(i : ℕ))^6) at hc
  rw [Algebra.smul_def, mul_pow, hp, ← map_pow F, ← map_pow F, ← map_mul F] at hc
  exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom R K (E p)) F.injective).mp hc

/-- Over the entire finite parameter line, the normalization is generated
by (y) and (w=y^3/P(t)), with (w^2=Q(t)) and (y^3=P(t)w). -/
theorem eisensteinAffineIntegralClosure_eq_adjoin (hp : Function.Injective p) :
    integralClosure R (E p) = Algebra.adjoin R ({y p, secondaryCoordinate p} : Set (E p)) := by
  let S := Algebra.adjoin R ({y p, secondaryCoordinate p} : Set (E p))
  apply le_antisymm
  · intro x hx
    have hx' : IsIntegral R x := hx
    let B := characterBasis .eisenstein p
    have hY : y p ∈ S := Algebra.subset_adjoin (Set.mem_insert _ _)
    have hW : secondaryCoordinate p ∈ S := Algebra.subset_adjoin (Set.mem_insert_of_mem _
      (Set.mem_singleton _))
    rw [← B.sum_repr x]
    apply S.sum_mem
    intro i _
    obtain ⟨a, ha⟩ := eisenstein_coefficient_of_integral_power p hp i (B.repr x i)
      (coefficient_integral_power p x hx' i)
    let c := B.repr x i
    let F := algebraMap K (E p)
    have haE : algebraMap R (E p) a =
        F c * algebraMap R (E p) (characterDenominator p i) := by
      rw [IsScalarTower.algebraMap_apply R K (E p) a, ha, map_mul F,
        ← IsScalarTower.algebraMap_apply R K (E p)]
    change c • characterBasis .eisenstein p i ∈ S
    rw [characterBasis_apply, Algebra.smul_def]
    by_cases hi : i.val < 3
    · rw [characterDenominator, ite_eq_left hi, map_one, mul_one] at haE
      rw [← haE]
      exact S.mul_mem (S.algebraMap_mem a) (pow_mem hY _)
    · have hnum : (i : ℕ) = 3 + (i.val - 3) := by omega
      have he : F c * (y p)^(i : ℕ) =
          (algebraMap R (E p) a * secondaryCoordinate p) * (y p)^(i.val - 3) := by
        rw [characterDenominator, ite_eq_right hi] at haE
        calc
          F c * (y p)^(i : ℕ) = F c * ((y p)^3 * (y p)^(i.val - 3)) := by
            nth_rw 1 [hnum]
            rw [pow_add]
          _ = _ := by rw [coveringCoordinate_cubed, haE]; ring
      rw [he]
      exact S.mul_mem (S.mul_mem (S.algebraMap_mem a) hW) (pow_mem hY _)
  · apply Algebra.adjoin_le
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact primary_integral p
    · rcases Set.mem_singleton_iff.mp hz with rfl
      exact secondary_integral p

#print axioms eisensteinAffineIntegralClosure_eq_adjoin

end

end Mumford.CyclicEisensteinAffineNormalization
