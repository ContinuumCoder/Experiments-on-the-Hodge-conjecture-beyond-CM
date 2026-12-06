import MumfordUpstream.EisensteinDeckPairingNorm

/-! The weighted adjacent intersection product is independent of the
initial sheet of either interval. -/

namespace MumfordUpstream.BranchRayIntersection

open Finset

variable {K : Type*} [Field K] [CharZero K]

private theorem periodicSix_mod {A : Type*} (U : ℕ → A) (h : ∀ n, U (n+6) = U n) (n : ℕ) :
    U n = U (n%6) := by
  have ht (x k : ℕ) : U (x+6*k) = U x := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,h,ih]
  exact (congrArg U (Nat.mod_add_div n 6)).symm.trans (ht _ _)

private theorem sum_six_rotate_weight (x : K) (hx : x^6 = 1) (V : ℕ → K)
    (hV : ∀ n, V (n+6) = V n) (n : ℕ) :
    ∑ j : Fin 6, x^(n+j.val)*V (n+j.val) = ∑ j : Fin 6, x^j.val*V j.val := by
  let s : Fin 6 := ⟨n%6,Nat.mod_lt _ (by decide)⟩
  let e : Fin 6 ≃ Fin 6 := Equiv.addLeft s
  have hp (k : ℕ) : x^(k+6) = x^k := by rw [pow_add,hx,mul_one]
  refine Fintype.sum_equiv e _ _ fun j => ?_
  have h : (e j).val = (n+j.val)%6 := by
    change (n%6+j.val)%6 = (n+j.val)%6
    omega
  rw [h,← periodicSix_mod (x^·) hp,← periodicSix_mod V hV]

theorem eisenstein_weighted_product_shift (z : K) (hz : z^6 = 1) (V : ℕ → K)
    (hV : ∀ n, V (n+6) = V n) (n : ℕ) :
    ((∑ j : Fin 6, z^j.val*V j.val)/6)*((∑ j : Fin 6, (z⁻¹)^j.val*V j.val)/6) =
      ((∑ j : Fin 6, z^j.val*V (n+j.val))/6)*((∑ j : Fin 6, (z⁻¹)^j.val*V (n+j.val))/6) := by
  have hNZ : z ≠ 0 := by intro h; simp [h] at hz
  have hi6 : (z⁻¹)^6 = 1 := by rw [inv_pow,hz,inv_one]
  have hSum (x : K) (hx : x^6 = 1) :
      ∑ j : Fin 6, x^j.val*V j.val = x^n * ∑ j : Fin 6, x^j.val*V (n+j.val) := by
    rw [mul_sum,← sum_six_rotate_weight x hx V hV n]
    apply sum_congr rfl
    intro _ _
    rw [pow_add,mul_assoc]
  rw [hSum z hz,hSum z⁻¹ hi6]
  have hp : z^n*(z⁻¹)^n = 1 := by rw [← mul_pow,mul_inv_cancel₀ hNZ,one_pow]
  calc
    _ = (z^n*(z⁻¹)^n)*(((∑ j : Fin 6, z^j.val*V (n+j.val))/6)*
        ((∑ j : Fin 6, (z⁻¹)^j.val*V (n+j.val))/6)) := by ring
    _ = _ := by rw [hp,one_mul]

theorem eisenstein_weights_doubleBranch (x : K) (V : ℕ → K) (U : Fin 3 → K)
    (hOdd : ∀ n, Odd n → V n = 0) (hEven : ∀ n : Fin 3, V (2*n.val) = U n) :
    ∑ j : Fin 6, x^j.val*V j.val = ∑ j : Fin 3, (x^2)^j.val*U j := by
  have h1 := hOdd 1 (by decide)
  have h3 := hOdd 3 (by decide)
  have h5 := hOdd 5 (by decide)
  have h0 : V 0 = U 0 := hEven 0
  have h2 : V 2 = U 1 := hEven 1
  have h4 : V 4 = U 2 := hEven 2
  norm_num [Fin.sum_univ_succ,h0,h1,h2,h3,h4,h5,← pow_mul]

/-- The native interval profile may start at any of the six possible
relative sheets. Its two opposite weighted averages have the same product. -/
theorem normalized_simpleBranch_periodic_norm (z : K) (hz : z^2-z+1 = 0)
    (V : ℕ → K) (hV : ∀ n, V (n+6) = V n) (n : ℕ) (s : K)
    (h0 : V n = s) (h1 : V (n+1) = -s) (h2 : V (n+2) = -s)
    (h3 : V (n+3) = 0) (h4 : V (n+4) = 0) (h5 : V (n+5) = s) :
    ((∑ j : Fin 6, z^j.val*V j.val)/6)*((∑ j : Fin 6, (z⁻¹)^j.val*V j.val)/6) = s^2/4 := by
  have hz3 : z^3 = -1 := by linear_combination (z+1)*hz
  have hz6 : z^6 = 1 := by rw [show (6:ℕ) = 3*2 by decide,pow_mul,hz3]; norm_num
  have hi6 : (z⁻¹)^6 = 1 := by rw [inv_pow,hz6,inv_one]
  have hS (x : K) (hx : x^6 = 1) :
      ∑ j : Fin 6, x^j.val*V j.val = s*(x^(n+5)+x^(n+6)-x^(n+7)-x^(n+8)) := by
    rw [← sum_six_rotate_weight x hx V hV n]
    norm_num [Fin.sum_univ_succ,h0,h1,h2,h3,h4,h5]
    rw [show n+7 = (n+1)+6 by omega,show n+8 = (n+2)+6 by omega]
    rw [pow_add x n 6,pow_add x (n+1) 6,pow_add x (n+2) 6,hx]
    ring
  rw [hS z hz6,hS z⁻¹ hi6]
  exact normalized_simpleBranch_crossing_norm z hz (n+5) s

#print axioms normalized_simpleBranch_periodic_norm
#print axioms eisenstein_weighted_product_shift
#print axioms eisenstein_weights_doubleBranch

end MumfordUpstream.BranchRayIntersection
