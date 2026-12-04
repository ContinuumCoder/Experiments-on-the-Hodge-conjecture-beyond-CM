import MumfordUpstream.ComplexSpanningInvariance

/-! The sign character of complex generators descends to the rational range. -/

namespace MumfordUpstream.ComplexSpanningInvariance

open scoped TensorProduct

noncomputable section

variable {U V : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]

theorem odd_on_rational_range {ι : Type*} (T : U →ₗ[ℚ] V) (g : Module.End ℚ V)
    (w : ι → ℂ ⊗[ℚ] V) (hspan : (T.baseChange ℂ).range = Submodule.span ℂ (Set.range w))
    (hodd : ∀ i, g.baseChange ℂ (w i) = -w i) (x : U) : g (T x) = -T x := by
  have hneg : (-g).baseChange ℂ = -(g.baseChange ℂ) :=
    map_neg (LinearMap.baseChangeHom ℚ ℂ V V) g
  have h (i : ι) : (-g).baseChange ℂ (w i) = w i := by
    rw [hneg, LinearMap.neg_apply, hodd, neg_neg]
  have hx := fixed_on_rational_range T (-g) w hspan h x
  exact (neg_eq_iff_eq_neg.mp hx)

#print axioms odd_on_rational_range

end
end MumfordUpstream.ComplexSpanningInvariance
