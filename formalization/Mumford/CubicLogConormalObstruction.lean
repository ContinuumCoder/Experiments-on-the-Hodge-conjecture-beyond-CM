import Mumford.CubicNativePrincipalResidueLift

/-! The conormal differential realizes the logarithmic obstruction in
exterior forms restricted to the divisor. -/

namespace Mumford.Cubic

open KaehlerDifferential Module
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

/-- The conormal image of the principal equation in the restricted
module of ambient differentials. -/
def principalConormalDifferential (t : A) : normalTensor K t :=
  KaehlerDifferential.kerCotangentToTensor K A (hypersurfaceRing t)
    (Ideal.toCotangent _ ⟨t, by
      exact RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton t)))⟩)

theorem principalConormalDifferential_eq (t : A) :
    principalConormalDifferential (K := K) t = 1 ⊗ₜ[A] D K A t := by
  rw [principalConormalDifferential, KaehlerDifferential.kerCotangentToTensor_toCotangent]

/-- Wedge with the conormal image and restrict to the divisor. -/
def conormalLogObstruction (q : ℕ) (t : A) :
    (⋀[A]^q Ω[A⁄K]) →ₗ[A] (⋀[hypersurfaceRing t]^(q+1) (normalTensor K t)) :=
  (toHypersurfaceExterior (K := K) (q+1) t).comp (logNumeratorMap q t)

theorem conormalLogObstruction_val (q : ℕ) (t : A) (w : ⋀[A]^q Ω[A⁄K]) :
    (conormalLogObstruction q t w).val =
      ExteriorAlgebra.ι (hypersurfaceRing t) (principalConormalDifferential (K := K) t) *
        (toHypersurfaceExterior (K := K) q t w).val := by
  rw [principalConormalDifferential_eq]
  exact toHypersurfaceExterior_logNumeratorMap_val q t w

/-- The kernel of the conormal wedge is the native logarithmic
numerator module, without a normal-coordinate hypothesis on the divisor. -/
theorem conormalLogObstruction_ker {ι : Type*} [Fintype ι] [LinearOrder ι]
    (b : Basis ι A Ω[A⁄K]) (q : ℕ) (t : A) :
    LinearMap.ker (conormalLogObstruction (K := K) q t) = logNumeratorLattice q t := by
  ext w
  change toHypersurfaceExterior (K := K) (q+1) t (logNumeratorMap q t w) = 0 ↔
    w ∈ logNumeratorLattice q t
  rw [toHypersurfaceExterior_eq_zero_iff b]
  change (∃ v, logNumeratorMap q t w = t • v) ↔ (∃ v, t • v = logNumeratorMap q t w)
  exact exists_congr (fun v => ⟨fun h => h.symm, fun h => h.symm⟩)

#print axioms principalConormalDifferential_eq
#print axioms conormalLogObstruction_ker

end
end Mumford.Cubic
