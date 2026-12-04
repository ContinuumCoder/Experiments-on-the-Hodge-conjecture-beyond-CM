import Mathlib

/-!
# Divisor products in the middle Künneth summand

The cohomological degrees of the three divisor generators on `A × A` are
`(2,0)`, `(1,1)`, and `(0,2)`. Their products survive in bidegree `(2,2)`
only as the product of the two factor classes and the square of the mixed
class. The commutative ring can be the even cohomology algebra. Its three
divisor generators and the degree projection are inputs.
-/

namespace Mumford.DivisorProducts

variable {K R H : Type*} [Field K] [CommRing R] [Algebra K R]
  [AddCommGroup H] [Module K H]

def projectedProducts (D : Submodule K R) (π : R →ₗ[K] H) : Submodule K H :=
  Submodule.span K {z | ∃ x ∈ D, ∃ y ∈ D, z = π (x * y)}

/-- With one possible mixed divisor class, only two products contribute to
the middle `(2,2)` Künneth summand. The four vanishing inputs follow from
their Künneth degrees when `π` is the middle projection. -/
theorem projectedProducts_of_three_divisor_generators (left mixed right : R)
    (π : R →ₗ[K] H) (hll : π (left * left) = 0) (hlm : π (left * mixed) = 0)
    (hmr : π (mixed * right) = 0) (hrr : π (right * right) = 0) :
    projectedProducts (Submodule.span K {left, mixed, right}) π =
      Submodule.span K {π (left * right), π (mixed * mixed)} := by
  let D := Submodule.span K ({left, mixed, right} : Set R)
  have hml : π (mixed * left) = 0 := by rwa [mul_comm]
  have hrm : π (right * mixed) = 0 := by rwa [mul_comm]
  have hrl : π (right * left) = π (left * right) := by rw [mul_comm]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change x ∈ D at hx
    change y ∈ D at hy
    obtain ⟨a, b, c, rfl⟩ := (Submodule.mem_span_triple (R := K)).mp hx
    obtain ⟨d, e, f, rfl⟩ := (Submodule.mem_span_triple (R := K)).mp hy
    apply (Submodule.mem_span_pair (R := K)).mpr
    refine ⟨a * f + c * d, b * e, ?_⟩
    simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_smul, map_add, map_smul, hll, hlm, hml, hmr, hrm, hrr, hrl, smul_zero,
      add_zero, zero_add, add_smul]
    rw [mul_comm d c, mul_comm e b, mul_comm f a]
    abel
  · apply Submodule.span_le.mpr
    intro z hz
    have hleft : left ∈ D := Submodule.subset_span (by simp)
    have hmixed : mixed ∈ D := Submodule.subset_span (by simp)
    have hright : right ∈ D := Submodule.subset_span (by simp)
    rcases (Set.mem_insert_iff.mp hz) with rfl | hz
    · exact Submodule.subset_span ⟨left, hleft, right, hright, rfl⟩
    · rw [Set.mem_singleton_iff] at hz
      subst z
      exact Submodule.subset_span ⟨mixed, hmixed, mixed, hmixed, rfl⟩

end Mumford.DivisorProducts
