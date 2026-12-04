import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.TensorProduct.Quotient

/-! For an affine morphism, the ideal of its scheme-theoretic image
extends to the ideal of the image after flat scalar extension. -/

namespace MumfordUpstream

open Algebra TensorProduct
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

theorem affineImage_ker_flat
    (R S A : Type) [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] [Module.Flat R S] :
    RingHom.ker (algebraMap S (S ⊗[R] A)) =
      (RingHom.ker (algebraMap R A)).map (algebraMap R S) := by
  let f : R →ₐ[R] A := Algebra.algHom R R A
  let I := RingHom.ker f.toRingHom
  let Q := Ideal.quotientKerEquivRange f
  let j : (R ⧸ I) →ₐ[R] A := f.range.val.comp Q.toAlgHom
  have hj : Function.Injective j :=
    (show Function.Injective f.range.val from Subtype.val_injective).comp Q.injective
  let L := j.toLinearMap.lTensor S
  have hL : Function.Injective L := Module.Flat.lTensor_preserves_injective_linearMap _ hj
  let E := Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I
  apply SetLike.ext
  intro s
  change (algebraMap S (S ⊗[R] A)) s = 0 ↔ s ∈ I.map (algebraMap R S)
  have hEval : (algebraMap S (S ⊗[R] A)) s =
      L (E (Ideal.Quotient.mk (I.map (algebraMap R S)) s)) := by
    rw [Algebra.TensorProduct.quotIdealMapEquivTensorQuot_mk]
    change s ⊗ₜ[R] (1 : A) = s ⊗ₜ[R] j 1
    rw [map_one]
  rw [hEval, ← L.map_zero, hL.eq_iff]
  have hzero : E (0 : S ⧸ I.map (algebraMap R S)) = 0 := map_zero E
  rw [← hzero, E.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]

#print axioms affineImage_ker_flat

end

end MumfordUpstream
