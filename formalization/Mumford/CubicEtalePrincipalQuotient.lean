import Mumford.CubicNativePrincipalConormal
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Etale.Basic

/-! The principal quotient of an étale chart is étale over the
principal quotient of its polynomial coordinate ring. -/

namespace Mumford.Cubic

open scoped TensorProduct

noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

private theorem principalIdeal_le_comap (x : R) :
    Ideal.span {x} ≤ Ideal.comap (algebraMap R A) (Ideal.span {algebraMap R A x}) := by
  rw [Ideal.span_le]
  exact fun a ha => (Set.mem_singleton_iff.mp ha).symm ▸
    Ideal.subset_span (Set.mem_singleton (algebraMap R A x))

def hypersurfaceQuotientAlgebra (x : R) :
    Algebra (hypersurfaceRing x) (hypersurfaceRing (algebraMap R A x)) :=
  Ideal.Quotient.algebraQuotientOfLEComap (principalIdeal_le_comap (A := A) x)

theorem hypersurfaceQuotient_tower {K : Type*} [CommRing K] [Algebra K R] [Algebra K A]
    [IsScalarTower K R A] (x : R) :
    letI := hypersurfaceQuotientAlgebra (A := A) x
    IsScalarTower K (hypersurfaceRing x) (hypersurfaceRing (algebraMap R A x)) := by
  letI := hypersurfaceQuotientAlgebra (A := A) x
  apply IsScalarTower.of_algebraMap_eq
  intro r
  change Ideal.Quotient.mk _ (algebraMap K A r) = Ideal.Quotient.mk _ (algebraMap R A (algebraMap K R r))
  rw [← IsScalarTower.algebraMap_apply]

private def quotientTensorRingEquiv (x : R) :
    (hypersurfaceRing x ⊗[R] A) ≃ₐ[R] hypersurfaceRing (algebraMap R A x) := by
  let I := Ideal.span {x}
  let l := Algebra.TensorProduct.lid R A
  have hMap : Ideal.span {algebraMap R A x} =
      (I.map (algebraMap R (R ⊗[R] A))).map (l : R ⊗[R] A →+* A) := by
    rw [Ideal.map_map, Ideal.map_span, Set.image_singleton]
    change Ideal.span {algebraMap R A x} = Ideal.span {l (algebraMap R (R ⊗[R] A) x)}
    rw [AlgEquiv.commutes]
  exact (Algebra.TensorProduct.quotientTensorEquiv R A R I).trans
    (Ideal.quotientEquivAlg _ _ l hMap)

private theorem quotientTensorRingEquiv_tmul (x r : R) (a : A) :
    quotientTensorRingEquiv x ((Ideal.Quotient.mk (Ideal.span {x})) r ⊗ₜ[R] a) =
      (Ideal.Quotient.mk (Ideal.span {algebraMap R A x})) (r • a) := by
  simp only [quotientTensorRingEquiv,AlgEquiv.trans_apply,Algebra.TensorProduct.quotientTensorEquiv_apply_tmul,
    Ideal.quotientEquivAlg_mk,Algebra.TensorProduct.lid_tmul]

def hypersurfaceTensorEquiv (x : R) :
    letI := hypersurfaceQuotientAlgebra (A := A) x
    (hypersurfaceRing x ⊗[R] A) ≃ₐ[hypersurfaceRing x] hypersurfaceRing (algebraMap R A x) := by
  letI := hypersurfaceQuotientAlgebra (A := A) x
  apply AlgEquiv.ofRingEquiv (f := (quotientTensorRingEquiv (A := A) x).toRingEquiv)
  intro r
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective r
  change quotientTensorRingEquiv x ((Ideal.Quotient.mk (Ideal.span {x})) r ⊗ₜ[R] 1) =
    Ideal.Quotient.mk (Ideal.span {algebraMap R A x}) (algebraMap R A r)
  rw [quotientTensorRingEquiv_tmul,Algebra.smul_def,mul_one]

theorem hypersurfaceQuotient_etale [Algebra.Etale R A] (x : R) :
    letI := hypersurfaceQuotientAlgebra (A := A) x
    Algebra.Etale (hypersurfaceRing x) (hypersurfaceRing (algebraMap R A x)) := by
  letI := hypersurfaceQuotientAlgebra (A := A) x
  exact Algebra.Etale.of_equiv (hypersurfaceTensorEquiv (A := A) x)

theorem hypersurfaceQuotient_isPushout (x : R) :
    letI := hypersurfaceQuotientAlgebra (A := A) x
    letI := hypersurfaceQuotient_tower (K := R) (A := A) x
    Algebra.IsPushout R (hypersurfaceRing x) A (hypersurfaceRing (algebraMap R A x)) := by
  let := hypersurfaceQuotientAlgebra (A := A) x
  let := hypersurfaceQuotient_tower (K := R) (A := A) x
  refine ⟨IsBaseChange.of_equiv (hypersurfaceTensorEquiv (A := A) x).toLinearEquiv ?_⟩
  intro a
  change quotientTensorRingEquiv x ((Ideal.Quotient.mk (Ideal.span {x})) (1 : R) ⊗ₜ[R] a) = _
  simp only [quotientTensorRingEquiv_tmul, one_smul]
  rfl

#print axioms hypersurfaceQuotient_etale
#print axioms hypersurfaceQuotient_isPushout

end
end Mumford.Cubic
