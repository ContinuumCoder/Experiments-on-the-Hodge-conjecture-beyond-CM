import Mumford.LocalizedQuadraticCover
import Mumford.PolynomialParameterSpecialization

/-! Specializing a parameter in an affine open of a quadratic cover. -/

namespace Mumford.QuadraticCover

open Mumford.PolynomialParameter Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

private abbrev evalOver (t : K) : A[X] →ₐ[K] A :=
  (Polynomial.aeval (algebraMap K A t)).restrictScalars K

private abbrev oldR (r d : A[X]) := LocalizedRootAlgebra r d
private abbrev newR (r d : A[X]) (t : K) := LocalizedRootAlgebra (evalOver t r) (evalOver t d)
private abbrev x (r d : A[X]) := algebraMap A[X] (oldR r d) X
private abbrev F (r d : A[X]) (t : K) := FibreRing (x r d) t
private abbrev π (r d : A[X]) (t : K) := specialization (x r d) t

private abbrev targetBase (r d : A[X]) (t : K) : A[X] →ₐ[K] newR r d t :=
  (Algebra.algHom K A (newR r d t)).comp (evalOver t)

private abbrev targetRoot (r d : A[X]) (t : K) : newR r d t :=
  localizedRoot (evalOver t r) (evalOver t d)

private theorem targetRoot_sq (r d : A[X]) (t : K) : (targetRoot r d t) ^ 2 = targetBase r d t r :=
  localizedRoot_sq (evalOver t r) (evalOver t d)

private theorem targetDenom_isUnit (r d : A[X]) (t : K) : IsUnit (targetBase r d t d) :=
  localizedBase_isUnit (evalOver t r) (evalOver t d)

private def down (r d : A[X]) (t : K) : oldR r d →ₐ[K] newR r d t :=
  localizedRootLift r d (targetBase r d t) (targetRoot r d t) (targetRoot_sq r d t) (targetDenom_isUnit r d t)

private theorem down_base (r d : A[X]) (t : K) (v : A[X]) :
    down r d t (algebraMap A[X] (oldR r d) v) = algebraMap A (newR r d t) (evalOver t v) :=
  localizedRootLift_base r d (targetBase r d t) (targetRoot r d t) (targetRoot_sq r d t) (targetDenom_isUnit r d t) v

private theorem down_root (r d : A[X]) (t : K) :
    down r d t (localizedRoot r d) = localizedRoot (evalOver t r) (evalOver t d) :=
  localizedRootLift_root r d (targetBase r d t) (targetRoot r d t) (targetRoot_sq r d t) (targetDenom_isUnit r d t)

private theorem down_parameter (r d : A[X]) (t : K) :
    down r d t (x r d) = algebraMap K (newR r d t) t := by
  rw [down_base]
  change algebraMap A (newR r d t) (Polynomial.aeval (algebraMap K A t) X) = _
  rw [Polynomial.aeval_X, ← IsScalarTower.algebraMap_apply]

private def descended (r d : A[X]) (t : K) : F r d t →ₐ[K] newR r d t :=
  Ideal.Quotient.liftₐ (equationIdeal (x r d) t) (down r d t) (by
    change equationIdeal (x r d) t ≤ RingHom.ker (down r d t).toRingHom
    rw [equationIdeal,Ideal.span_singleton_le_iff_mem]
    change down r d t (x r d - algebraMap K (oldR r d) t) = 0
    rw [map_sub,down_parameter,AlgHom.commutes,sub_self])

private theorem descended_π (r d : A[X]) (t : K) (u : oldR r d) :
    descended r d t (π r d t u) = down r d t u := rfl

private def fibreBase (r d : A[X]) (t : K) : A →ₐ[K] F r d t :=
  (π r d t).comp ((Algebra.algHom K A[X] (oldR r d)).comp
    ((IsScalarTower.toAlgHom K A A[X])))

private theorem π_base (r d : A[X]) (t : K) (f : A[X]) :
    π r d t (algebraMap A[X] (oldR r d) f) = fibreBase r d t (evalOver t f) := by
  have h : ((π r d t).toRingHom.comp (algebraMap A[X] (oldR r d))) =
      (fibreBase r d t).toRingHom.comp (evalOver t).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      change π r d t (algebraMap A[X] (oldR r d) (C a)) =
        fibreBase r d t (Polynomial.aeval (algebraMap K A t) (C a))
      rw [Polynomial.aeval_C]
      rfl
    · change π r d t (x r d) = fibreBase r d t (Polynomial.aeval (algebraMap K A t) X)
      rw [specialization_parameter,Polynomial.aeval_X,AlgHom.commutes]
  exact DFunLike.congr_fun h f

private theorem lifted_sq (r d : A[X]) (t : K) :
    (π r d t (localizedRoot r d)) ^ 2 = fibreBase r d t (evalOver t r) := by
  rw [← map_pow,localizedRoot_sq,π_base]

private theorem lifted_unit (r d : A[X]) (t : K) : IsUnit (fibreBase r d t (evalOver t d)) := by
  rw [← π_base]
  exact (localizedBase_isUnit r d).map (π r d t)

private def ascend (r d : A[X]) (t : K) : newR r d t →ₐ[K] F r d t :=
  localizedRootLift (evalOver t r) (evalOver t d) (fibreBase r d t) (π r d t (localizedRoot r d))
    (lifted_sq r d t) (lifted_unit r d t)

private theorem ascend_base (r d : A[X]) (t : K) (v : A) :
    ascend r d t (algebraMap A (newR r d t) v) = fibreBase r d t v :=
  localizedRootLift_base (evalOver t r) (evalOver t d) (fibreBase r d t) _ (lifted_sq r d t) (lifted_unit r d t) v

private theorem ascend_root (r d : A[X]) (t : K) :
    ascend r d t (localizedRoot (evalOver t r) (evalOver t d)) = π r d t (localizedRoot r d) :=
  localizedRootLift_root (evalOver t r) (evalOver t d) (fibreBase r d t) _ (lifted_sq r d t) (lifted_unit r d t)

/-- Taking the fixed parameter fibre commutes with the explicit quadratic
presentation and with the removal of its indicated branch boundary. -/
def localizedQuadraticSpecialization (r d : A[X]) (t : K) : F r d t ≃ₐ[K] newR r d t := by
  refine AlgEquiv.ofAlgHom (descended r d t) (ascend r d t) ?_ ?_
  · apply localizedRootAlgHom_ext
    · intro v
      change descended r d t (ascend r d t (algebraMap A _ v)) = algebraMap A _ v
      rw [ascend_base]
      change descended r d t (π r d t (algebraMap A[X] _ (C v))) = _
      rw [descended_π,down_base]
      change algebraMap A _ (Polynomial.aeval (algebraMap K A t) (C v)) = _
      rw [Polynomial.aeval_C]
      rfl
    · change descended r d t (ascend r d t (localizedRoot _ _)) = _
      rw [ascend_root,descended_π,down_root]
      rfl
  · have h : ((ascend r d t).comp (descended r d t)).comp (π r d t) = π r d t := by
      apply localizedRootAlgHom_ext
      · intro v
        change ascend r d t (descended r d t (π r d t (algebraMap A[X] _ v))) = _
        rw [descended_π,down_base,ascend_base,π_base]
      · change ascend r d t (descended r d t (π r d t (localizedRoot r d))) = _
        rw [descended_π,down_root,ascend_root]
    apply AlgHom.ext
    intro u
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective u
    exact DFunLike.congr_fun h v

#print axioms localizedQuadraticSpecialization

end
end Mumford.QuadraticCover
