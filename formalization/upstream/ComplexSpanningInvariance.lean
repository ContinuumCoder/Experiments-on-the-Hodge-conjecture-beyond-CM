import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.Analysis.Complex.Basic

/-! Passing from invariance of the marked complex words to invariance
of the rational classes on which the Gaussian trace acts. -/

namespace MumfordUpstream.ComplexSpanningInvariance

open scoped TensorProduct

noncomputable section

variable {U V : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]

private theorem faithfullyFlatOfFree {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Nontrivial M] [Module.Free R M] : Module.FaithfullyFlat R M :=
  inferInstance

/-- Extension of scalars from the rationals to the complex numbers detects zero. -/
theorem one_tmul_eq_zero_iff (x : V) : (1 : ℂ) ⊗ₜ[ℚ] x = 0 ↔ x = 0 := by
  let : Module.Free ℚ ℂ := Module.Free.of_basis (Module.Basis.ofVectorSpace ℚ ℂ)
  let : Module.FaithfullyFlat ℚ ℂ := faithfullyFlatOfFree
  exact Module.FaithfullyFlat.one_tmul_eq_zero_iff ℚ V (A := ℂ) x

/-- If the complexified range of `T` is spanned by fixed vectors, the
corresponding rational range is fixed by the original rational action. -/
theorem fixed_on_rational_range {ι : Type*} (T : U →ₗ[ℚ] V) (g : Module.End ℚ V)
    (w : ι → ℂ ⊗[ℚ] V) (hspan : (T.baseChange ℂ).range = Submodule.span ℂ (Set.range w))
    (hfix : ∀ i, g.baseChange ℂ (w i) = w i) (x : U) : g (T x) = T x := by
  let D := g.baseChange ℂ - LinearMap.id
  have hspan' : Submodule.span ℂ (Set.range w) ≤ D.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change g.baseChange ℂ (w i) - w i = 0
    rw [hfix, sub_self]
  have hT : (T.baseChange ℂ).range ≤ D.ker := hspan.symm ▸ hspan'
  have hz := hT (LinearMap.mem_range_self (T.baseChange ℂ) ((1 : ℂ) ⊗ₜ[ℚ] x))
  change g.baseChange ℂ (T.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] x)) -
    T.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℚ] x) = 0 at hz
  rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, ← TensorProduct.tmul_sub] at hz
  exact sub_eq_zero.mp ((one_tmul_eq_zero_iff (g (T x) - T x)).mp hz)

#print axioms one_tmul_eq_zero_iff
#print axioms fixed_on_rational_range

end
end MumfordUpstream.ComplexSpanningInvariance
