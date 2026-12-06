import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.Content

/-! Dividing by the common polynomial gcd gives a tuple with a
nonzero specialization at every scalar of the ground field. -/

namespace Mumford

open scoped Polynomial

noncomputable section

variable {k ι : Type*} [Field k] [Fintype ι]

theorem exists_primitive_polynomial_vector (v : ι → k[X]) (hv : v ≠ 0) :
    ∃ (g : k[X]) (_ : g ≠ 0) (w : ι → k[X]),
      (∀ i, v i = g * w i) ∧ ∀ t : k, (fun i => (w i).eval t) ≠ 0 := by
  classical
  let g := (Finset.univ : Finset ι).gcd v
  have hg : g ≠ 0 := by
    intro h0
    apply hv
    funext i
    exact Finset.gcd_eq_zero_iff.mp h0 i (Finset.mem_univ i)
  choose w hw using (fun i : ι => Finset.gcd_dvd (s := (Finset.univ : Finset ι)) (f := v) (Finset.mem_univ i))
  refine ⟨g,hg,w,hw,fun t h0 => ?_⟩
  have hFac (i : ι) : Polynomial.X - Polynomial.C t ∣ w i :=
    Polynomial.dvd_iff_isRoot.mpr (congrFun h0 i)
  have hD : g * (Polynomial.X - Polynomial.C t) ∣ g := by
    apply Finset.dvd_gcd
    intro i _
    rw [hw i]
    exact mul_dvd_mul_left g (hFac i)
  obtain ⟨b,hb⟩ := hD
  have hUnit : (1 : k[X]) = (Polynomial.X - Polynomial.C t) * b := by
    apply mul_left_cancel₀ hg
    simpa only [mul_one,mul_assoc] using hb
  have he := congrArg (Polynomial.eval t) hUnit
  simpa using he

#print axioms exists_primitive_polynomial_vector

end
end Mumford
