import Mumford.CyclicPeriodMeromorphicEigenspaces

/-! A primitive meromorphic eigendifferential has the unique
coefficient of `(dt/y^k)` used in the analytic charts. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Module

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {K : Type*} [Field K] [CharZero K] (b : CoverType) (p : IncidenceIndex → K)
variable [Fact (Irreducible (coverPolynomial b p))]

def normalizedDifferential (k : ℕ) (f : RatFunc K) : CurveDifferential b p :=
  (algebraMap (RatFunc K) (CurveField b p) f / coveringCoordinate b p ^ k) • dt b p

theorem normalizedDifferential_injective (k : ℕ) : Function.Injective (normalizedDifferential b p k) := by
  intro f g h
  have hE := congrArg (curveDifferentialCoordinate b p) h
  simp only [normalizedDifferential,map_smul,curveDifferentialCoordinate_dt,smul_eq_mul,mul_one] at hE
  have hY := pow_ne_zero k (coveringCoordinate_ne_zero b p)
  have hC := congrArg (fun a : CurveField b p => a * coveringCoordinate b p ^ k) hE
  rw [div_mul_cancel₀ _ hY,div_mul_cancel₀ _ hY] at hC
  exact (algebraMap (RatFunc K) (CurveField b p)).injective hC

theorem normalizedDifferential_of_deck_eigen (zeta : RatFunc K)
    (hζ : IsPrimitiveRoot zeta b.coverDegree) (k : ℕ) (hk : 0 < k) (hk' : k ≤ b.coverDegree)
    (w : CurveDifferential b p)
    (hw : deckDifferential b p zeta hζ.pow_eq_one w =
      (algebraMap (RatFunc K) (CurveField b p) (zeta ^ (b.coverDegree-k))) • w) :
    ∃! f : RatFunc K, w = normalizedDifferential b p k f := by
  let j : Fin b.coverDegree := ⟨b.coverDegree-k, Nat.sub_lt (Nat.pos_of_ne_zero b.coverDegree_ne_zero) hk⟩
  obtain ⟨c,hc,_⟩ := (deck_eigendifferential_iff b p zeta hζ w j).mp hw
  let g := algebraMap K[X] (RatFunc K) (coverBranchPolynomial b p)
  have hForm : w = normalizedDifferential b p k (c*g) := by
    rw [hc,normalizedDifferential]
    congr 1
    apply (eq_div_iff (pow_ne_zero k (coveringCoordinate_ne_zero b p))).mpr
    rw [Algebra.smul_def,mul_assoc,←pow_add]
    change algebraMap (RatFunc K) (CurveField b p) c *
      coveringCoordinate b p ^ (b.coverDegree-k+k) = _
    rw [Nat.sub_add_cancel hk',coveringCoordinate_pow,map_mul]
  exact ⟨c*g,hForm,fun f hf => normalizedDifferential_injective b p k (hf.symm.trans hForm)⟩

#print axioms normalizedDifferential_injective
#print axioms normalizedDifferential_of_deck_eigen

end

end Mumford.CyclicPeriodField
