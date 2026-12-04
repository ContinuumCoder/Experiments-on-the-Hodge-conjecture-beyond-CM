import Mumford.CubicNewtonFanData
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Certificates for every chart and pair of charts in the Newton fan
subdivision. Products and inequalities are verified over the integers. -/

namespace Mumford.Cubic.Toric

open Matrix

set_option maxRecDepth 12000
set_option maxHeartbeats 15000000

def chartMatrix (a : Fin 29) : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j => (ray ((chart a).point i) j : ℤ)

def chartInverse (a : Fin 29) : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of (inverseRows a)

theorem chartMatrix_mul_inverse (a : Fin 29) : chartMatrix a * chartInverse a = 1 := by
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  change (∑ k, (ray ((chart a).point i) k : ℤ) * inverseRows a k j) = if i = j then 1 else 0
  revert a i j
  decide

/-- Every listed maximal cone is smooth, with its displayed integral inverse. -/
theorem chartMatrix_unimodular (a : Fin 29) : IsUnit (chartMatrix a).det :=
  Matrix.isUnit_det_of_right_inverse (chartMatrix_mul_inverse a)

def exponentWeight (p : Fin 11) (v : Fin 6) : ℕ := ∑ k, ray p k * vertexExponent v k

/-- The entire cone belongs to the normal cone of the indicated monomial. -/
theorem chart_has_common_minimum (a : Fin 29) (i : Fin 5) (v : Fin 6) :
    exponentWeight ((chart a).point i) (chart a).vertex ≤ exponentWeight ((chart a).point i) v := by
  revert a i v
  decide

theorem chart_points_injective (a : Fin 29) : Function.Injective (chart a).point := by
  intro i j
  revert a i j
  decide

theorem noncoordinate_ray_positive (p : Fin 11) (hp : 5 ≤ p.val) (i : Fin 5) : 0 < ray p i := by
  revert p i
  decide

theorem coordinate_ray (p : Fin 11) (hp : p.val < 5) (i : Fin 5) :
    ray p i = if p.val = i.val then 1 else 0 := by
  revert p i
  decide

theorem chart_has_positive_ray (a : Fin 29) : ∃ i : Fin 5, 5 ≤ ((chart a).point i).val := by
  revert a
  decide

def rayInChart (p : Fin 11) (b : Fin 29) : Prop := ∃ j : Fin 5, p = (chart b).point j

instance (p : Fin 11) (b : Fin 29) : Decidable (rayInChart p b) :=
  inferInstanceAs (Decidable (∃ j : Fin 5, p = (chart b).point j))

/-- A supporting linear form for an ordered pair of distinct cones.
The sign makes it nonnegative on the first and nonpositive on the second. -/
def pairSeparator (a b : Fin 29) (i : Fin 5) : ℤ :=
  let code := separatorCode a b
  let n : Fin 222 := ⟨(code.natAbs - 1) % 222, Nat.mod_lt _ (by decide)⟩
  if 0 ≤ code then separators n i else -separators n i

def separatorValue (a b : Fin 29) (p : Fin 11) : ℤ := ∑ i, pairSeparator a b i * (ray p i : ℤ)

theorem pairSeparator_on_first (a b : Fin 29) (hne : a ≠ b) (i : Fin 5) :
    let p := (chart a).point i
    if rayInChart p b then separatorValue a b p = 0 else 0 < separatorValue a b p := by
  revert a b i
  decide

theorem pairSeparator_on_second (a b : Fin 29) (hne : a ≠ b) (i : Fin 5) :
    let p := (chart b).point i
    if rayInChart p a then separatorValue a b p = 0 else separatorValue a b p < 0 := by
  revert a b i
  decide

#print axioms chartMatrix_unimodular
#print axioms chart_has_common_minimum
#print axioms pairSeparator_on_first
#print axioms pairSeparator_on_second

end Mumford.Cubic.Toric
