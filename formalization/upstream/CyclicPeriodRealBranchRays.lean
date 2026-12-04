import MumfordUpstream.CyclicPeriodOpenBranchDisk
import OAI.AlgebraicTopology.Cohomology.Singular.ChartBalls
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! The rays above the two real half-intervals have alternating
arguments in the actual finite uniformizer. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Metric Set Topology Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

def intervalBranchRayAngle (m k : ℕ) : ℝ := ((k : ℝ) * Real.pi) / m

def intervalBranchRay (m k : ℕ) (r : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((intervalBranchRayAngle m k : ℂ) * Complex.I)

theorem intervalBranchRayAngle_strictMono {m : ℕ} (hm : 0 < m) :
    StrictMono (intervalBranchRayAngle m) := by
  intro i j hij
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast hij) Real.pi_pos)
    (by exact_mod_cast hm)

theorem intervalBranchRayAngle_lt_two_pi {m k : ℕ} (hk : k < 2*m) :
    intervalBranchRayAngle m k < 2 * Real.pi := by
  have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  apply (div_lt_iff₀ hm).mpr
  have hMR : (k : ℝ) < 2 * m := by exact_mod_cast hk
  have h := mul_lt_mul_of_pos_right hMR Real.pi_pos
  linarith only [show (2 : ℝ)*m*Real.pi = 2*Real.pi*m by ring, h]

theorem norm_intervalBranchRay (m k : ℕ) (r : ℝ) :
    ‖intervalBranchRay m k r‖ = |r| := by
  simp only [intervalBranchRay, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_ofReal_mul_I, mul_one]

theorem intervalBranchRay_pow {m : ℕ} (hm : m ≠ 0) (k : ℕ) (r : ℝ) :
    (intervalBranchRay m k r)^m = (r : ℂ)^m * (-1 : ℂ)^k := by
  rw [intervalBranchRay, mul_pow, ← Complex.exp_nat_mul]
  congr 1
  have hC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hA : (m : ℂ) * ((intervalBranchRayAngle m k : ℂ) * Complex.I) =
      (k : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
    push_cast [intervalBranchRayAngle]
    field_simp
    <;> ring
  rw [hA, Complex.exp_nat_mul]
  have hPi : Complex.exp ((Real.pi : ℂ) * Complex.I) = -1 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi, Real.sin_pi]
    simp
  rw [hPi]

/-- Every nonzero solution over either real half-ray lies on one of the
listed angular rays, with parity determined by the real half-ray. -/
theorem intervalBranchRay_of_signed_power {m : ℕ} (hm : m ≠ 0) {r : ℝ} (hr : 0 < r)
    {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) {z : ℂ}
    (hz : z ^ m = (r : ℂ)^m * σ) :
    ∃ k < 2 * m, z = intervalBranchRay m k r ∧ (-1 : ℂ)^k = σ := by
  let ξ := z / (r : ℂ)
  have hR : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hξ : ξ^m = σ := by
    change (z / (r : ℂ)) ^ m = σ
    rw [div_pow,hz]
    exact mul_div_cancel_left₀ σ (pow_ne_zero _ hR)
  have hξ₂ : ξ ^ (2*m) = 1 := by
    rw [Nat.mul_comm, pow_mul, hξ]
    rcases hσ with h | h <;> rw [h] <;> norm_num
  have hM : 2*m ≠ 0 := Nat.mul_ne_zero (by decide) hm
  letI : NeZero (2*m) := ⟨hM⟩
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((1 : ℕ) : ℂ) / ((2*m : ℕ) : ℂ)))
  have hζ : IsPrimitiveRoot ζ (2*m) :=
    Complex.isPrimitiveRoot_exp_of_coprime 1 (2*m) hM (Nat.coprime_one_left _)
  obtain ⟨k,hk,hkξ⟩ := hζ.eq_pow_of_pow_eq_one hξ₂
  have hAngle : ζ^k = Complex.exp ((intervalBranchRayAngle m k : ℂ) * Complex.I) := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    unfold intervalBranchRayAngle
    push_cast
    field_simp
  have hzR : z = intervalBranchRay m k r := by
    change z = (r : ℂ) * Complex.exp ((intervalBranchRayAngle m k : ℂ) * Complex.I)
    rw [← hAngle,hkξ,mul_comm]
    exact (div_eq_iff hR).mp (show z / (r : ℂ) = ξ from rfl)
  have hEq := hz
  rw [hzR, intervalBranchRay_pow hm] at hEq
  exact ⟨k,hk,hzR,mul_left_cancel₀ (pow_ne_zero _ hR) hEq⟩

/-- Multiplication by the unit direction of the even ray shifts the
angular index by that even amount. -/
theorem intervalBranchRay_rotate (m j k : ℕ) (r : ℝ) :
    intervalBranchRay m (2*j) 1 * intervalBranchRay m k r =
    intervalBranchRay m (k + 2*j) r := by
  have hAdd : intervalBranchRayAngle m (k + 2*j) =
      intervalBranchRayAngle m (2*j) + intervalBranchRayAngle m k := by
    unfold intervalBranchRayAngle
    push_cast
    rw [add_mul,add_div,add_comm]
  rw [intervalBranchRay,intervalBranchRay,intervalBranchRay,hAdd,Complex.ofReal_add,add_mul,
    Complex.exp_add,Complex.ofReal_one,one_mul]
  ring

/-- The unwrapped angular indexing is periodic with one full turn. -/
theorem intervalBranchRay_add_turn {m : ℕ} (hm : m ≠ 0) (k : ℕ) (r : ℝ) :
    intervalBranchRay m (k + 2*m) r = intervalBranchRay m k r := by
  have hTurn : intervalBranchRayAngle m (2*m) = 2 * Real.pi := by
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    unfold intervalBranchRayAngle
    push_cast
    field_simp
  have hRay : intervalBranchRay m (2*m) 1 = 1 := by
    simp only [intervalBranchRay,hTurn,Complex.ofReal_one,one_mul,Complex.ofReal_mul,Complex.ofReal_ofNat]
    exact Complex.exp_two_pi_mul_I
  rw [← intervalBranchRay_rotate,hRay,one_mul]

/-- On the compact normalization the even and odd rays of the one
ramified disk lift the right and left half-intervals respectively. -/
theorem exists_compactPeriod_realBranchRays (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (i : IncidenceIndex) :
    ∃ (R : ℝ) (_hR : 0 < R)
      (u : C((ball (0 : ℂ) R : Set ℂ), schemeComplexPoints (compactPeriodOver b p hp))),
      IsOpenEmbedding u ∧ ContractibleSpace (range u) ∧
      ∀ (k : ℕ) (r : ℝ) (_hr : 0 ≤ r) (_hrR : r < R),
        ∃ s : ball (0 : ℂ) R,
          s.val = intervalBranchRay (ramificationIndex b i) k r ∧
          schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (u s) =
            finiteParameterPoint (p i + (r : ℂ) ^ ramificationIndex b i * (-1 : ℂ)^k) := by
  obtain ⟨R,hR,u,hu,hProj,_⟩ := exists_compactPeriod_openBranchDisk b p hp i
  have : ContractibleSpace (ball (0 : ℂ) R) :=
    (convex_ball (0 : ℂ) R).contractibleSpace ⟨0, mem_ball_self hR⟩
  have hContract : ContractibleSpace (range u) := hu.toIsEmbedding.toHomeomorph.symm.contractibleSpace
  refine ⟨R,hR,u,hu,hContract,fun k r hr hrR => ?_⟩
  have hm : ramificationIndex b i ≠ 0 := by have := ramificationIndex_ge_two b i; omega
  let s : ball (0 : ℂ) R := ⟨intervalBranchRay (ramificationIndex b i) k r, by
    rw [mem_ball_zero_iff, norm_intervalBranchRay, abs_of_nonneg hr]
    exact hrR⟩
  refine ⟨s,rfl,?_⟩
  rw [hProj]
  change finiteParameterPoint (p i + (intervalBranchRay (ramificationIndex b i) k r)^ramificationIndex b i) = _
  rw [intervalBranchRay_pow hm]

#print axioms intervalBranchRayAngle_strictMono
#print axioms intervalBranchRayAngle_lt_two_pi
#print axioms intervalBranchRay_of_signed_power
#print axioms intervalBranchRay_rotate
#print axioms intervalBranchRay_add_turn
#print axioms exists_compactPeriod_realBranchRays

end

end MumfordUpstream.CyclicPeriodCompactCurve
