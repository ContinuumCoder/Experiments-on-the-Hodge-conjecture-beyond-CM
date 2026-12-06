import Mumford.PolynomialParameterSpecialization

/-! Maps taking a chosen parameter to a scalar factor through the
actual affine fibre of that parameter. -/

namespace Mumford.PolynomialParameter

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {k A R : Type} [CommRing k] [CommRing A] [Algebra k A] [CommRing R] [Algebra k R]

def specializationLift (z : A) (c : k) (f : A →ₐ[k] R) (h : f z = algebraMap k R c) :
    FibreRing z c →ₐ[k] R :=
  Ideal.Quotient.liftₐ (equationIdeal z c) f (by
    change equationIdeal z c ≤ RingHom.ker f.toRingHom
    rw [equationIdeal,Ideal.span_singleton_le_iff_mem]
    change f (z-algebraMap k A c) = 0
    rw [map_sub,h,f.commutes,sub_self])

theorem specializationLift_apply (z : A) (c : k) (f : A →ₐ[k] R)
    (h : f z = algebraMap k R c) (x : A) : specializationLift z c f h (specialization z c x) = f x := rfl

theorem specialization_surj (z : A) (c : k) : Function.Surjective (specialization z c) :=
  Ideal.Quotient.mk_surjective

#print axioms specializationLift_apply

end
end Mumford.PolynomialParameter
