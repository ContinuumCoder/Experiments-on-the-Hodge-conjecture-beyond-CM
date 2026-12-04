import Mumford.CyclicPeriodLogarithmicEquation

/-! A primitive for an infinitesimal cyclic-cover period cannot have a
finite pole. In the cleared equation the first nonzero coefficient at
a denominator root is a nonzero multiple of its multiplicity plus the
local branch weight. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem primitive_pole_contradiction (a : ℂ) (n e : ℕ) (he : e ≤ 1)
    (N Q Q₀ D D₀ L V : ℂ[X])
    (hQ : Q = (X-C a)^(n+1) * Q₀) (hD : D = (X-C a)^e * D₀)
    (hN₀ : N.eval a ≠ 0) (hQ₀ : Q₀.eval a ≠ 0)
    (hLocal : ((n+1 : ℕ) : ℂ) * D₀.eval a + L.eval a * (0:ℂ)^(1-e) ≠ 0)
    (hEquation : (N.derivative*Q - N*Q.derivative)*D - L*N*Q = V*Q^2) : False := by
  let z : ℂ[X] := X-C a
  let J := C ((n+1 : ℕ) : ℂ) * Q₀ + z * Q₀.derivative
  let W := N.derivative*z*Q₀ - N*J
  have hz : z ≠ 0 := X_sub_C_ne_zero a
  have hz₀ : z.eval a = 0 := by simp [z]
  change Q = z^(n+1)*Q₀ at hQ
  change D = z^e*D₀ at hD
  have hQ' : Q.derivative = z^n * J := by
    rw [hQ,derivative_mul,derivative_pow]
    have hZ : z.derivative = 1 := by simp [z]
    rw [hZ,Nat.add_sub_cancel,pow_succ]
    dsimp only [J]
    ring
  have hW : N.derivative*Q - N*Q.derivative = z^n*W := by
    rw [hQ',hQ,pow_succ]
    dsimp only [W]
    ring
  have hQ₁ : Q = z^(n+e) * (z^(1-e)*Q₀) := by
    rw [←mul_assoc,←pow_add,show n+e+(1-e)=n+1 by omega,hQ]
  have hQ₂ : Q^2 = z^(n+e) * (z^(n+2-e)*Q₀^2) := by
    rw [hQ,mul_pow,←pow_mul,←mul_assoc,←pow_add,show n+e+(n+2-e)=(n+1)*2 by omega]
  have hEq : W*D₀ - L*N*z^(1-e)*Q₀ = V*z^(n+2-e)*Q₀^2 := by
    apply mul_left_cancel₀ (pow_ne_zero (n+e) hz)
    calc
      z^(n+e) * (W*D₀ - L*N*z^(1-e)*Q₀) = (N.derivative*Q - N*Q.derivative)*D - L*N*Q := by
        rw [hW,hD,hQ₁,pow_add]
        ring
      _ = V*Q^2 := hEquation
      _ = z^(n+e) * (V*z^(n+2-e)*Q₀^2) := by rw [hQ₂]; ring
  have hJe : J.eval a = ((n+1 : ℕ):ℂ) * Q₀.eval a := by
    simp [J,eval_add,eval_mul,hz₀]
  have hWe : W.eval a = -(N.eval a * (((n+1 : ℕ):ℂ) * Q₀.eval a)) := by
    simp [W,eval_sub,eval_mul,hz₀,hJe]
  have hEv := congrArg (Polynomial.eval a) hEq
  simp only [eval_sub,eval_mul,eval_pow,hWe,hz₀,zero_pow (by omega : n+2-e ≠ 0),mul_zero,zero_mul] at hEv
  apply (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hN₀) hQ₀) hLocal)
  linear_combination hEv

private theorem eval_num_ne_zero_of_coprime (N Q : ℂ[X]) (hC : IsCoprime N Q)
    (a : ℂ) (hQ : IsRoot Q a) : N.eval a ≠ 0 := by
  obtain ⟨u,v,he⟩ := hC
  intro hN
  have h := congrArg (Polynomial.eval a) he
  rw [eval_add,eval_mul,eval_mul,eval_one,hN,hQ.eq_zero,mul_zero,mul_zero,zero_add] at h
  exact zero_ne_one h

/-- A coprime denominator in the exactness equation has no finite zero. -/
theorem clearedPeriodEquation_denominator_no_root (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (v : IncidenceIndex → ℂ) (c : ℂ) (N Q : ℂ[X]) (hQ : Q ≠ 0)
    (hC : IsCoprime N Q) (he : clearedPeriodEquation b p v c N Q)
    (a : ℂ) : ¬ IsRoot Q a := by
  intro ha
  let n := Q.rootMultiplicity a - 1
  have hM : n+1 = Q.rootMultiplicity a := Nat.sub_add_cancel ((rootMultiplicity_pos hQ).mpr ha)
  obtain ⟨Q₀,hFact,hQ₀⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hQ a
  rw [←hM] at hFact
  have hQeval : Q₀.eval a ≠ 0 := fun h => hQ₀ (dvd_iff_isRoot.mpr h)
  let D := markedDivisorPolynomial p
  let L := periodLogDerivativePolynomial b p
  let V := periodVelocityPolynomial b p v - C c * D
  by_cases hB : a ∈ Set.range p
  · obtain ⟨i,rfl⟩ := hB
    refine primitive_pole_contradiction (p i) n 1 (by decide) N Q Q₀ D (markedDivisorComplement p i)
      L V hFact (by simpa only [pow_one] using markedDivisorPolynomial_factor p i)
      (eval_num_ne_zero_of_coprime N Q hC _ ha) hQeval ?_ he
    rw [show L.eval (p i) = periodWeight b i * (markedDivisorComplement p i).eval (p i) from
      periodLogDerivativePolynomial_eval_marked b p i]
    simp only [Nat.sub_self,pow_zero,mul_one,← add_mul]
    exact mul_ne_zero (periodWeight_add_nat_ne_zero b i (n+1))
      ((markedDivisorDerivative_eval p i) ▸ markedDivisorDerivative_ne_zero p hp i)
  · refine primitive_pole_contradiction a n 0 (by decide) N Q Q₀ D D L V hFact (by simp)
      (eval_num_ne_zero_of_coprime N Q hC _ ha) hQeval ?_ he
    simp only [Nat.sub_zero,pow_one,mul_zero,add_zero]
    apply mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    change (evalRingHom a) (markedDivisorPolynomial p) ≠ 0
    rw [markedDivisorPolynomial_eq_prod,map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    simp only [map_sub,coe_evalRingHom,eval_X,eval_C,sub_ne_zero]
    exact fun h => hB ⟨i,h.symm⟩

theorem clearedPeriodEquation_denominator_eq_one (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (v : IncidenceIndex → ℂ) (c : ℂ) (N Q : ℂ[X]) (hQ : Q.Monic)
    (hC : IsCoprime N Q) (he : clearedPeriodEquation b p v c N Q) : Q = 1 := by
  by_contra hn
  have hdeg : Q.degree ≠ 0 := by
    rw [degree_eq_natDegree hQ.ne_zero]
    exact fun h => hn (hQ.natDegree_eq_zero.mp (WithBot.coe_eq_coe.mp h))
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root Q hdeg
  exact clearedPeriodEquation_denominator_no_root b p hp v c N Q hQ.ne_zero hC he a ha

#print axioms clearedPeriodEquation_denominator_no_root
#print axioms clearedPeriodEquation_denominator_eq_one

end

end Mumford.CyclicPeriodField
