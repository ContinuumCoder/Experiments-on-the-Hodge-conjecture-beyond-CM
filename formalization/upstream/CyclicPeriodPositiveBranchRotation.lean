import MumfordUpstream.CyclicPeriodLiftedBranchRay
import MumfordUpstream.CyclicBranchDiskReplacement

/-! The positive primitive deck generator and the indexing of actual
rays in each compact branch disk. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Metric Set Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000

/-- The counterclockwise generator used to order the projected rays. -/
def positivePrimitiveDeckRoot (b : CoverType) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (b.coverDegree : ℂ))

theorem positivePrimitiveDeckRoot_isPrimitive (b : CoverType) :
    IsPrimitiveRoot (positivePrimitiveDeckRoot b) b.coverDegree :=
  Complex.isPrimitiveRoot_exp b.coverDegree b.coverDegree_ne_zero

theorem positivePrimitiveDeckRoot_gaussian : positivePrimitiveDeckRoot .gaussian = Complex.I := by
  unfold positivePrimitiveDeckRoot
  rw [show (CoverType.gaussian.coverDegree : ℂ) = 4 by norm_num [CoverType.coverDegree]]
  rw [show 2 * (Real.pi : ℂ) * Complex.I / 4 = (Real.pi : ℂ) / 2 * Complex.I by ring]
  exact Complex.exp_pi_div_two_mul_I

private theorem positiveDeckPower_coverDegree (b : CoverType) (j : ℕ) :
    (positivePrimitiveDeckRoot b ^ j)^b.coverDegree = 1 := by
  rw [pow_right_comm,(positivePrimitiveDeckRoot_isPrimitive b).pow_eq_one,one_pow]

/-- The stabilizer of an actual point over the branch value is exactly
the multiples of its branch exponent in the positive deck rotation. -/
theorem compactPeriodPositiveDeckPower_fixes_branch_iff
    (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (i : IncidenceIndex) (x : schemeComplexPoints (compactPeriodOver b p hp))
    (hx : schemeComplexPoints.map (compactPeriodProjectionOver b p hp) x = finiteParameterPoint (p i))
    (j : ℕ) :
    compactPeriodDeckPointMap b p hp (positivePrimitiveDeckRoot b ^ j)
      (positiveDeckPower_coverDegree b j) x = x ↔ branchExponent b i ∣ j := by
  rw [compactPeriod_branchPoint_fixed_iff b p hp i x hx, ← pow_mul,
    (positivePrimitiveDeckRoot_isPrimitive b).pow_eq_one_iff_dvd,
    ← index_mul_branchExponent b i, Nat.mul_comm j (ramificationIndex b i)]
  exact Nat.mul_dvd_mul_iff_left (by have := ramificationIndex_ge_two b i; omega)

/-- One stabilizer step advances two angular positions, even at a
doubled Eisenstein branch value. -/
theorem positiveDeckStabilizerPower_eq_ray (b : CoverType) (i : IncidenceIndex) (j : ℕ) :
    positivePrimitiveDeckRoot b ^ (branchExponent b i * j) =
      intervalBranchRay (ramificationIndex b i) (2*j) 1 := by
  let m := ramificationIndex b i
  let e := branchExponent b i
  have hm : m ≠ 0 := by have := ramificationIndex_ge_two b i; omega
  have hde : m * e = b.coverDegree := index_mul_branchExponent b i
  have he : e ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hde
    exact b.coverDegree_ne_zero hde.symm
  have hC : (m : ℂ) * (e : ℂ) = b.coverDegree := by exact_mod_cast hde
  rw [positivePrimitiveDeckRoot, ← Complex.exp_nat_mul, intervalBranchRay,Complex.ofReal_one,one_mul]
  congr 1
  unfold intervalBranchRayAngle
  push_cast
  rw [← hC]
  have hmC : (ramificationIndex b i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have heC : (branchExponent b i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr he
  dsimp only [m,e]
  field_simp [hmC,heC] <;> ring

/-- The positive stabilizer moves the actual point of the chosen
branch ray to the point of the next prescribed ray in the same disk. -/
theorem compactPeriodPositiveDeckStabilizerPower_rayTip
    (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (i : IncidenceIndex) {r s : ℝ} (hs : |s| < r)
    (u : C(ball (0 : ℂ) r, schemeComplexPoints (compactPeriodOver b p hp)))
    (hU : ∀ (a : ℂ) (ha : a ^ ramificationIndex b i = 1) (hNorm : ‖a‖ = 1) (z : ball (0 : ℂ) r),
      schemeComplexPoints.map (compactPeriodDeckOver b p hp a (branchRotation_coverDegree_eq_one b i ha)).hom
        (u z) = u (finiteBranchDiskRotate a hNorm z))
    (j k : ℕ) :
    compactPeriodDeckPointMap b p hp (positivePrimitiveDeckRoot b ^ (branchExponent b i*j))
      (positiveDeckPower_coverDegree b _) (u (branchRayTip r s hs (ramificationIndex b i) k)) =
        u (branchRayTip r s hs (ramificationIndex b i) (k+2*j)) := by
  let m := ramificationIndex b i
  let d := positivePrimitiveDeckRoot b ^ (branchExponent b i * j)
  have hDeck : d ^ m = 1 := by
    change (positivePrimitiveDeckRoot b ^ (branchExponent b i * j))^m = 1
    rw [← pow_mul,show (branchExponent b i*j)*m = b.coverDegree*j by
      rw [← index_mul_branchExponent b i]; ring, pow_mul,
      (positivePrimitiveDeckRoot_isPrimitive b).pow_eq_one,one_pow]
  have hNorm : ‖d‖ = 1 := by
    change ‖positivePrimitiveDeckRoot b ^ (branchExponent b i * j)‖ = 1
    rw [norm_pow,(positivePrimitiveDeckRoot_isPrimitive b).norm'_eq_one b.coverDegree_ne_zero,one_pow]
  refine (hU d hDeck hNorm _).trans ?_
  apply congrArg u
  apply Subtype.ext
  change d * intervalBranchRay m k s = intervalBranchRay m (k+2*j) s
  rw [show d = intervalBranchRay m (2*j) 1 from positiveDeckStabilizerPower_eq_ray b i j,
    intervalBranchRay_rotate]

#print axioms compactPeriodPositiveDeckPower_fixes_branch_iff
#print axioms positiveDeckStabilizerPower_eq_ray
#print axioms compactPeriodPositiveDeckStabilizerPower_rayTip

end

end MumfordUpstream.CyclicPeriodCompactCurve
