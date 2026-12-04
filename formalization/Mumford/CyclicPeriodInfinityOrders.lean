import Mumford.CyclicPeriodFiniteOrders
import Mumford.CyclicPeriodInfinityChart
import Mathlib.Algebra.Polynomial.Reverse

/-! Exact order at infinity using the reciprocal coordinate of the
actual cover and the leading coefficient of a polynomial. -/

namespace Mumford.CyclicPeriodField

open Polynomial Filter Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

/-- The coefficient of `(A(t)/D(t)) dt/y^k` in the infinity chart
`t=s⁻¹`, `y=s⁻²u(s)`. -/
def infinityDifferentialCoefficient (k : ℕ) (A D : ℂ[X]) (u : ℂ → ℂ) (s : ℂ) : ℂ :=
  A.eval s⁻¹ * (-(s⁻¹)^2) / (D.eval s⁻¹ * ((s⁻¹)^2 * u s)^k)

def infinityDifferentialOrder (k : ℕ) (A D : ℂ[X]) : ℤ :=
  ((2*k : ℕ) : ℤ) - 2 - (A.natDegree : ℤ) + (D.natDegree : ℤ)

private theorem eval_inv_eq_reverse (P : ℂ[X]) (s : ℂ) (hs : s ≠ 0) :
    P.eval s⁻¹ = P.reverse.eval s / s^P.natDegree := by
  let : Invertible s⁻¹ := invertibleOfNonzero (inv_ne_zero hs)
  simpa [invOf_eq_inv,eval₂_id,inv_pow,div_eq_mul_inv] using
    (eval₂_reverse_mul_pow (RingHom.id ℂ) s⁻¹ P).symm

private theorem infinityDifferentialCoefficient_meromorphic (k : ℕ) (A D : ℂ[X])
    (u : ℂ → ℂ) (hu : AnalyticAt ℂ u 0) :
    MeromorphicAt (infinityDifferentialCoefficient k A D u) 0 := by
  have hI : MeromorphicAt (fun s : ℂ => s⁻¹) 0 := analyticAt_id.meromorphicAt.inv
  have hP (P : ℂ[X]) : MeromorphicAt (fun s : ℂ => P.eval s⁻¹) 0 := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => simpa only [eval_add,Pi.add_def] using hP.add hQ
    | monomial m c => simpa only [eval_monomial,Pi.mul_def,Pi.pow_def] using (MeromorphicAt.const c 0).mul (hI.pow m)
  exact ((hP A).mul (hI.pow 2).neg).div ((hP D).mul (((hI.pow 2).mul hu.meromorphicAt).pow k))

/-- The actual meromorphic order is the difference of degrees with the
factor at infinity contributed by the cyclic coordinate and `dt`. -/
theorem infinityDifferentialCoefficient_order (k : ℕ) (A D : ℂ[X]) (hA : A ≠ 0) (hD : D ≠ 0)
    (u : ℂ → ℂ) (hu : AnalyticAt ℂ u 0) (hu₀ : u 0 ≠ 0) :
    meromorphicOrderAt (infinityDifferentialCoefficient k A D u) 0 =
      (infinityDifferentialOrder k A D : WithTop ℤ) := by
  have hF := infinityDifferentialCoefficient_meromorphic k A D u hu
  apply (meromorphicOrderAt_eq_int_iff hF).mpr
  have hR (P : ℂ[X]) : AnalyticAt ℂ (fun s => P.reverse.eval s) 0 := polynomial_eval_analyticAt _ _
  have hR₀ (P : ℂ[X]) (hP : P ≠ 0) : P.reverse.eval (0:ℂ) ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero,coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr hP
  let g (s : ℂ) := (-A.reverse.eval s) / (D.reverse.eval s * (u s)^k)
  have hg : AnalyticAt ℂ g 0 := (hR A).neg.div ((hR D).mul (hu.pow k))
    (mul_ne_zero (hR₀ D hD) (pow_ne_zero _ hu₀))
  refine ⟨g,hg,div_ne_zero (neg_ne_zero.mpr (hR₀ A hA)) (mul_ne_zero (hR₀ D hD) (pow_ne_zero _ hu₀)),?_⟩
  have hS : ∀ᶠ s in 𝓝[≠] (0:ℂ), s ≠ 0 := self_mem_nhdsWithin
  have hn (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (hf₀ : f 0 ≠ 0) :
      ∀ᶠ s in 𝓝[≠] (0:ℂ), f s ≠ 0 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (hf.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hf₀))
  filter_upwards [hS,hn _ (hR D) (hR₀ D hD),hn _ hu hu₀] with s hs hDs hus
  change infinityDifferentialCoefficient k A D u s = (s-0) ^ infinityDifferentialOrder k A D * g s
  rw [infinityDifferentialCoefficient,eval_inv_eq_reverse A s hs,eval_inv_eq_reverse D s hs,sub_zero,
    infinityDifferentialOrder,zpow_add₀ hs,zpow_sub₀ hs,zpow_sub₀ hs,zpow_natCast,zpow_natCast,zpow_natCast,
    mul_pow, ←pow_mul]
  simp only [g,inv_pow]
  field_simp [hs,hDs,hus]

theorem infinityDifferentialCoefficient_extends_iff (k : ℕ) (A D : ℂ[X]) (hA : A ≠ 0) (hD : D ≠ 0)
    (u : ℂ → ℂ) (hu : AnalyticAt ℂ u 0) (hu₀ : u 0 ≠ 0) :
    (∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ infinityDifferentialCoefficient k A D u =ᶠ[𝓝[≠] 0] g) ↔
      0 ≤ infinityDifferentialOrder k A D := by
  rw [← (infinityDifferentialCoefficient_meromorphic k A D u hu).meromorphicOrderAt_nonneg_iff,
    infinityDifferentialCoefficient_order k A D hA hD u hu hu₀]
  exact WithTop.coe_le_coe

#print axioms infinityDifferentialCoefficient_order
#print axioms infinityDifferentialCoefficient_extends_iff

end

end Mumford.CyclicPeriodField
