import Mumford.CubicNewtonFanCertificate
import Mumford.CubicNewtonVertices

/-! The integer weights of the fan are identified with the actual
Newton support of the corrected local equations. -/

namespace Mumford.Cubic.Toric

open MvPolynomial
open scoped Polynomial

noncomputable section
set_option maxHeartbeats 3500000

/-- Coordinate order of the ray vectors. -/
def variableIndex : NewtonVariable ≃ Fin 5 where
  toFun
    | .z => 0
    | .p => 1
    | .q => 2
    | .r => 3
    | .t => 4
  invFun := ![.z,.p,.q,.r,.t]
  left_inv i := by cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

def naturalWeight (p : Fin 11) (i : NewtonVariable) : ℕ := ray p (variableIndex i)

def realWeight (p : Fin 11) (i : NewtonVariable) : ℝ := (naturalWeight p i : ℝ)

def minimumExponent (a : Fin 29) (i : Fin 5) : ℕ :=
  exponentWeight ((chart a).point i) (chart a).vertex

theorem rayWeight_cast (p : Fin 11) (d : NewtonVariable →₀ ℕ) :
    Finsupp.weight (realWeight p) d = (Finsupp.weight (naturalWeight p) d : ℝ) := by
  rw [Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
  simp [realWeight,Nat.cast_sum,nsmul_eq_mul]

theorem vertexWeight_eq (p : Fin 11) :
    (![2 * realWeight p .z, cubicWeight (realWeight p), 4 * realWeight p .t,
      4 * realWeight p .p, 4 * realWeight p .q, 4 * realWeight p .r] : Fin 6 → ℝ) =
      fun v => (exponentWeight p v : ℝ) := by
  funext v
  fin_cases v <;> simp [exponentWeight,vertexExponent,realWeight,naturalWeight,variableIndex,cubicWeight,
    Fin.sum_univ_succ,mul_comm,Nat.cast_add,Nat.cast_mul,add_assoc]

theorem chart_minimum_eq (a : Fin 29) (i : Fin 5) :
    newtonMinimum (realWeight ((chart a).point i)) = (minimumExponent a i : ℝ) := by
  let p := (chart a).point i
  let w := realWeight p
  unfold newtonMinimum
  change Finset.univ.inf' Finset.univ_nonempty
    (![2*w .z, cubicWeight w, 4*w .t, 4*w .p, 4*w .q, 4*w .r] : Fin 6 → ℝ) = _
  rw [vertexWeight_eq]
  apply le_antisymm
  · exact Finset.inf'_le _ (Finset.mem_univ (chart a).vertex)
  · apply Finset.le_inf'
    intro v _
    exact_mod_cast chart_has_common_minimum a i v

private def coordinateZeroVertex (p : Fin 11) : Fin 6 := if p.val = 0 then 2 else 0

private theorem coordinateZeroVertex_weight (p : Fin 11) (hp : p.val < 5) :
    exponentWeight p (coordinateZeroVertex p) = 0 := by
  revert p
  decide

theorem chart_coordinate_minimum_zero (a : Fin 29) (i : Fin 5) (hp : ((chart a).point i).val < 5) :
    minimumExponent a i = 0 := by
  exact Nat.eq_zero_of_le_zero ((chart_has_common_minimum a i _).trans
    (coordinateZeroVertex_weight ((chart a).point i) hp).le)

/-- The exponent of every term of the actual normalized polynomial is
at least the extracted monomial exponent in every chart coordinate. -/
theorem normalized_chart_exponent_le (κ δ : ℂ) (f : NewtonAxis → ℂ[X])
    (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f) (G : MvPolynomial NewtonVariable ℂ)
    (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i)
    (a : Fin 29) (i : Fin 5) (d : NewtonVariable →₀ ℕ)
    (hd : d ∈ (normalizedLocalPolynomial κ δ f + G).support) :
    minimumExponent a i ≤ Finsupp.weight (naturalWeight ((chart a).point i)) d := by
  by_cases hi : ((chart a).point i).val < 5
  · simp [chart_coordinate_minimum_zero a i hi]
  have hPos : ∀ k, 0 < realWeight ((chart a).point i) k := fun k => by
    change (0 : ℝ) < (ray ((chart a).point i) (variableIndex k) : ℝ)
    exact_mod_cast noncoordinate_ray_positive ((chart a).point i) (le_of_not_gt hi) (variableIndex k)
  have h := (normalized_with_remainder_support_minimum hPos κ δ f hκ ht G hG).1 d hd
  rw [chart_minimum_eq,rayWeight_cast] at h
  exact_mod_cast h

/-- The indicated torus face of the actual normalized witness equation
has no torus point at which every partial derivative vanishes. -/
theorem normalized_positive_face_nondegenerate (κ δ : ℂ) (f : NewtonAxis → ℂ[X])
    (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f) (G : MvPolynomial NewtonVariable ℂ)
    (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ i, d i)
    (w : NewtonVariable → ℝ) (hw : ∀ i, 0 < w i)
    (x : NewtonVariable → ℂ) (hx : ∀ i, x i ≠ 0) :
    ∃ j, eval x (pderiv j (weightedHomogeneousComponent w (newtonMinimum w)
      (normalizedLocalPolynomial κ δ f + G))) ≠ 0 := by
  rw [initial_normalizedLocalPolynomial_add_high_degree (newtonMinimum_supporting hw) κ δ f G hG]
  exact compactInitialFace_has_nonzero_partial hκ ht (newtonMinimum_supporting hw) x hx

#print axioms normalized_chart_exponent_le
#print axioms normalized_positive_face_nondegenerate

end
end Mumford.Cubic.Toric
