import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Specialization of a polynomial parameter is the quotient by the
difference of its assigned element and the chosen scalar. -/

namespace Mumford.PolynomialParameter

open AlgebraicGeometry CategoryTheory Limits Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {K S : Type} [CommRing K] [CommRing S] [Algebra K S]

def equationIdeal (u : S) (c : K) : Ideal S := Ideal.span {u - algebraMap K S c}

abbrev FibreRing (u : S) (c : K) := S ⧸ equationIdeal u c

abbrev specialization (u : S) (c : K) : S →ₐ[K] FibreRing u c := Ideal.Quotient.mkₐ K _

/-- A scalar-algebra change of coordinates commutes with taking the
fibre of the specified parameter. -/
def fibreRingCongr {T : Type} [CommRing T] [Algebra K T]
    (e : S ≃ₐ[K] T) (u : S) (v : T) (h : e u = v) (c : K) : FibreRing u c ≃ₐ[K] FibreRing v c :=
  Ideal.quotientEquivAlg _ _ e (by
    rw [equationIdeal,equationIdeal,Ideal.map_span,Set.image_singleton]
    change Ideal.span {v - algebraMap K T c} = Ideal.span {e (u - algebraMap K S c)}
    rw [map_sub,h,e.commutes])

theorem specialization_parameter (u : S) (c : K) :
    specialization u c u = algebraMap K (FibreRing u c) c := by
  apply sub_eq_zero.mp
  rw [← (specialization u c).commutes, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

variable (u : S) (c : K)

private abbrev F : CommRingCat.of K[X] ⟶ CommRingCat.of S :=
  CommRingCat.ofHom (Polynomial.aeval (R := K) u).toRingHom
private abbrev E : CommRingCat.of K[X] ⟶ CommRingCat.of K := CommRingCat.ofHom (evalRingHom c)
private abbrev J : CommRingCat.of S ⟶ CommRingCat.of (FibreRing u c) :=
  CommRingCat.ofHom (specialization u c).toRingHom
private abbrev M : CommRingCat.of K ⟶ CommRingCat.of (FibreRing u c) := CommRingCat.ofHom (algebraMap K _)

private theorem specializationSquare : F u ≫ J u c = E c ≫ M u c := by
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro a
    change specialization u c (aeval u (C a)) = algebraMap K (FibreRing u c) (eval c (C a))
    rw [Polynomial.aeval_C, eval_C, AlgHom.commutes]
  · change specialization u c (aeval u X) = algebraMap K (FibreRing u c) (eval c X)
    rw [Polynomial.aeval_X, eval_X, specialization_parameter]

private theorem coconeConstants (s : PushoutCocone (F u) (E c)) (a : K) :
    s.inl.hom (algebraMap K S a) = s.inr.hom a := by
  have h := RingHom.congr_fun (congrArg CommRingCat.Hom.hom s.condition) (C a)
  change s.inl.hom (aeval u (C a)) = s.inr.hom (eval c (C a)) at h
  rwa [Polynomial.aeval_C, eval_C] at h

private theorem coconeParameter (s : PushoutCocone (F u) (E c)) :
    s.inl.hom u = s.inl.hom (algebraMap K S c) := by
  have h := RingHom.congr_fun (congrArg CommRingCat.Hom.hom s.condition) X
  change s.inl.hom (aeval u X) = s.inr.hom (eval c X) at h
  rw [Polynomial.aeval_X, eval_X] at h
  exact h.trans (coconeConstants u c s c).symm

private def desc (s : PushoutCocone (F u) (E c)) : CommRingCat.of (FibreRing u c) ⟶ s.pt :=
  let f := s.inl.hom
  have hI : equationIdeal u c ≤ RingHom.ker f := by
    apply Ideal.span_le.mpr
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    change s.inl.hom (u - algebraMap K S c) = 0
    rw [map_sub,coconeParameter u c s,sub_self]
  CommRingCat.ofHom (Ideal.Quotient.lift _ f (fun _ hx => hI hx))

private theorem desc_left (s : PushoutCocone (F u) (E c)) : J u c ≫ desc u c s = s.inl := by
  apply CommRingCat.hom_ext
  rfl

private theorem desc_right (s : PushoutCocone (F u) (E c)) : M u c ≫ desc u c s = s.inr := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  have h := RingHom.congr_fun (congrArg CommRingCat.Hom.hom (desc_left u c s)) (algebraMap K S a)
  change (desc u c s).hom (specialization u c (algebraMap K S a)) = _ at h
  rw [AlgHom.commutes] at h
  exact h.trans (coconeConstants u c s a)

private theorem specialization_isPushout : IsPushout (F u) (E c) (J u c) (M u c) := by
  refine ⟨⟨specializationSquare u c⟩, ⟨PushoutCocone.IsColimit.mk _ (desc u c)
    (desc_left u c) (desc_right u c) ?_⟩⟩
  intro s f hf _
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact (RingHom.congr_fun (congrArg CommRingCat.Hom.hom hf) v).trans
    (RingHom.congr_fun (congrArg CommRingCat.Hom.hom (desc_left u c s)) v).symm

theorem specialization_isPullback :
    IsPullback (Spec.map (J u c)) (Spec.map (M u c)) (Spec.map (F u)) (Spec.map (E c)) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (specialization_isPushout u c)

#print axioms specialization_isPullback

end
end Mumford.PolynomialParameter
