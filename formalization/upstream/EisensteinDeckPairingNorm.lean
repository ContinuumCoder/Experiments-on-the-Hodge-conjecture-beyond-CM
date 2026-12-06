import MumfordUpstream.BranchStabilizerPairing
import MumfordUpstream.PeriodEdgeDifference

/-! An order-three deck orbit at a repeated branch contributes the
norm of the difference of two distinct character weights. -/

namespace MumfordUpstream.BranchRayIntersection

open Finset

variable {K : Type*} [Field K] [CharZero K]

private theorem cube_root_sum (z : K) (h₁ : z ≠ 1) (h₃ : z^3 = 1) :
    z^2+z+1 = 0 := by
  have h := calc
      (z-1)*(z^2+z+1) = z^3-1 := by ring
      _ = 0 := by rw [h₃,sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr h₁)

/-- The conjugate product of differences of distinct cubic-root
weights is three, independent of the selected branch phase. -/
theorem cubic_root_weight_difference_norm (z : K) (h₁ : z ≠ 1) (h₃ : z^3 = 1)
    (i j : Fin 3) (hij : i ≠ j) :
    (z^i.val - z^j.val) * ((z⁻¹)^i.val - (z⁻¹)^j.val) = 3 := by
  have hz : z ≠ 0 := by intro h; simp [h] at h₃
  have hInv : z⁻¹ = z^2 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ',h₃]
  have hSquare : (z^2)^2 = z := by
    calc
      _ = z^3*z := by ring
      _ = _ := by rw [h₃,one_mul]
  have hQuad := cube_root_sum z h₁ h₃
  fin_cases i <;> fin_cases j <;> first
    | exact False.elim (hij rfl)
    | norm_num [hInv,hSquare] <;>
        first
        | linear_combination -hQuad+h₃
        | linear_combination -hQuad+2*h₃
        | linear_combination -hQuad+2*h₃-z*h₃
        | linear_combination -hQuad

/-- If one of the three geometric pairings is zero and another is the
positive crossing, the signed orbit sum determines the norm without
choosing phases for the two remaining points. -/
theorem normalized_doubleBranch_crossing_norm (z : K) (h₁ : z ≠ 1) (h₃ : z^3 = 1)
    (u : Fin 3 → K) (s : K) (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : u i = s) (hj : u j = 0) (hTot : ∑ q, u q = 0) :
    let W := (∑ q : Fin 3, z^q.val * u q) / 6
    let W' := (∑ q : Fin 3, (z⁻¹)^q.val * u q) / 6
    W*W' = s^2 / 12 := by
  classical
  have hEnum : (univ : Finset (Fin 3)) = {i,j,k} := by
    symm
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ, Fintype.card_fin]
    simp [hij,hik,hjk]
  have hk : u k = -s := by
    rw [hEnum,sum_insert (by simp [hij,hik]),sum_insert (by simp [hjk]),sum_singleton,hi,hj,zero_add] at hTot
    linear_combination hTot
  have hWeight (x : K) :
      ∑ q : Fin 3, x^q.val*u q = (x^i.val - x^k.val)*s := by
    rw [hEnum,sum_insert (by simp [hij,hik]),sum_insert (by simp [hjk]),sum_singleton,hi,hj,hk,mul_zero,zero_add]
    ring
  dsimp only
  rw [hWeight z,hWeight z⁻¹]
  have hNorm := cubic_root_weight_difference_norm z h₁ h₃ i k hik
  calc
    _ = ((z^i.val-z^k.val)*((z⁻¹)^i.val-(z⁻¹)^k.val))* (s^2 / 36) := by ring
    _ = _ := by rw [hNorm]; ring

/-- For a simple branch the two successive positive crossings and
the next two negative crossings give this phase-independent norm. -/
theorem normalized_simpleBranch_crossing_norm (z : K) (hZ : z^2-z+1 = 0)
    (n : ℕ) (s : K) :
    let W := s*(z^n+z^(n+1)-z^(n+2)-z^(n+3))/6
    let W' := s*((z⁻¹)^n+(z⁻¹)^(n+1)-(z⁻¹)^(n+2)-(z⁻¹)^(n+3))/6
    W*W' = s^2/4 := by
  have hz : z ≠ 0 := by intro h; simp [h] at hZ
  have hInv : z⁻¹ = 1-z := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination -hZ
  have hOne : (1+z)*(1+z⁻¹) = 3 := by
    rw [hInv]
    linear_combination -hZ
  have hTwo : (1-z^2)*(1-(z⁻¹)^2) = 3 := by
    rw [hInv]
    linear_combination (z^2-z-3)*hZ
  have hPow : z^n*(z⁻¹)^n = 1 := by
    rw [← mul_pow,mul_inv_cancel₀ hz,one_pow]
  dsimp only
  calc
    _ = s^2/36 * (z^n*(z⁻¹)^n) * ((1+z)*(1+z⁻¹)) * ((1-z^2)*(1-(z⁻¹)^2)) := by
      rw [pow_add z n,pow_add z n,pow_add z n,pow_add z⁻¹ n,pow_add z⁻¹ n,pow_add z⁻¹ n]
      ring
    _ = _ := by rw [hPow,hOne,hTwo]; ring

/-- The two endpoint contributions of a perturbed interval, indexed
by the six powers of the positive deck generator. -/
def eisenstein_diagonalEndpointSigns (simple initial : Bool) : Fin 6 → ℤ :=
  match simple, initial with
  | true, true => ![-1,-1,0,0,1,1]
  | true, false => ![1,-1,-1,0,0,1]
  | false, true => ![-1,0,0,0,1,0]
  | false, false => ![1,0,-1,0,0,0]

def eisenstein_branchMultiplicity (simple : Bool) : ℕ := if simple then 3 else 1

private theorem eisenstein_diagonalEndpoint_weighted_sum
    (z : K) (hz : z^2-z+1 = 0) (simple initial : Bool) :
    ∑ j : Fin 6, z^j.val*(eisenstein_diagonalEndpointSigns simple initial j : K) =
      (if initial then -(3:K)/2 else (3:K)/2) -
        (eisenstein_branchMultiplicity simple : K)*(2*z-1)/2 := by
  have h₃ : z^3 = -1 := by linear_combination (z+1)*hz
  have h₄ : z^4 = -z := by
    calc
      _ = z^3*z := by ring
      _ = _ := by rw [h₃]; ring
  have h₅ : z^5 = 1-z := by
    calc
      _ = z^3*z^2 := by ring
      _ = _ := by rw [h₃]; linear_combination -hz
  cases simple <;> cases initial <;>
    norm_num [eisenstein_diagonalEndpointSigns,eisenstein_branchMultiplicity,Fin.sum_univ_succ,h₃,h₄,h₅] <;>
    (try ring) <;> linear_combination -hz

/-- The real parts at the two ends cancel even when their branch
weights differ. The remaining diagonal is proportional to the sum
of the two local multiplicities. -/
theorem normalized_eisenstein_diagonal_from_endpoint_signs
    (z : K) (hz : z^2-z+1 = 0) (left right : Bool) (s : K) :
    (∑ j : Fin 6, z^j.val *
      (s * (eisenstein_diagonalEndpointSigns left true j : K) +
       s * (eisenstein_diagonalEndpointSigns right false j : K))) / 6 =
      -s * ((eisenstein_branchMultiplicity left : K) + (eisenstein_branchMultiplicity right : K)) *
        (2*z-1)/12 := by
  have h (t initial : Bool) :
      ∑ j : Fin 6, z^j.val * (s * (eisenstein_diagonalEndpointSigns t initial j : K)) =
        s * ((if initial then -(3:K)/2 else (3:K)/2) -
          (eisenstein_branchMultiplicity t : K)*(2*z-1)/2) := by
    rw [← eisenstein_diagonalEndpoint_weighted_sum z hz,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [mul_add,Finset.sum_add_distrib,h]
  norm_num <;> ring
#print axioms cubic_root_weight_difference_norm
#print axioms normalized_doubleBranch_crossing_norm
#print axioms normalized_simpleBranch_crossing_norm
#print axioms normalized_eisenstein_diagonal_from_endpoint_signs

end MumfordUpstream.BranchRayIntersection

namespace MumfordUpstream

open CategoryTheory
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

/-- Three successive deck differences of one lift telescope on the
actual singular cycles and therefore also in compact homology. -/
theorem periodPathsDifference_cycle_three {X : TopCat.{0}}
    (a c e : TopCat.I ⟶ X)
    (hc₀ : c 0 = a 0) (hc₁ : c 1 = a 1) (he₀ : e 0 = c 0) (he₁ : e 1 = c 1) :
    ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c hc₀ hc₁) +
        ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) c e he₀ he₁) +
        ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) e a
          (he₀.trans hc₀).symm (he₁.trans hc₁).symm) = 0 := by
  rw [← map_add,← map_add]
  have h : periodPathsDifference (R := ℚ) a c hc₀ hc₁ + periodPathsDifference (R := ℚ) c e he₀ he₁ +
      periodPathsDifference (R := ℚ) e a (he₀.trans hc₀).symm (he₁.trans hc₁).symm = 0 := by
    apply Subtype.ext
    change (periodEdge (R := ℚ) c - periodEdge (R := ℚ) a) +
      (periodEdge (R := ℚ) e - periodEdge (R := ℚ) c) +
      (periodEdge (R := ℚ) a - periodEdge (R := ℚ) e) = 0
    abel
  rw [h,map_zero]

#print axioms periodPathsDifference_cycle_three

end

end MumfordUpstream
