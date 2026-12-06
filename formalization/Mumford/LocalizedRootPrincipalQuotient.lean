import Mumford.LocalizedQuadraticCover

/-! Quotienting the base by one equation commutes with the marked
quadratic cover. -/

namespace Mumford.QuadraticCover

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

abbrev principalIdeal (x : A) : Ideal A := Ideal.span {x}
abbrev principalQuotient (x : A) := A ⧸ principalIdeal x

def principalQuotientMap (K : Type) {A : Type} [CommRing K] [CommRing A] [Algebra K A] (x : A) :
    A →ₐ[K] principalQuotient x :=
  Ideal.Quotient.mkₐ K _

private theorem principalQuotientMap_eq_zero (x : A) : principalQuotientMap K x x = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

private abbrev oldRing (a d : A) := LocalizedRootAlgebra a d
private abbrev newRing (a d x : A) :=
  LocalizedRootAlgebra (principalQuotientMap K x a) (principalQuotientMap K x d)

private abbrev RQ (a d x : A) := principalQuotient (algebraMap A (oldRing a d) x)
private abbrev π (a d x : A) : oldRing a d →ₐ[K] RQ a d x :=
  principalQuotientMap K (algebraMap A (oldRing a d) x)

private def downBase (a d x : A) : A →ₐ[K] newRing (K := K) a d x :=
  (Algebra.algHom K (principalQuotient x) _).comp (principalQuotientMap K x)

private def down (a d x : A) : oldRing a d →ₐ[K] newRing (K := K) a d x := by
  let a' := principalQuotientMap K x a
  let d' := principalQuotientMap K x d
  have hs : localizedRoot a' d' ^ 2 = downBase (K := K) a d x a := localizedRoot_sq a' d'
  have hd : IsUnit (downBase (K := K) a d x d) := localizedBase_isUnit a' d'
  exact localizedRootLift a d (downBase a d x) (localizedRoot a' d') hs hd

private theorem down_base (a d x v : A) :
    down (K := K) a d x (algebraMap A (oldRing a d) v) = downBase (K := K) a d x v := by
  unfold down
  rw [localizedRootLift_base]

private theorem down_root (a d x : A) :
    down (K := K) a d x (localizedRoot a d) = localizedRoot _ _ :=
  by unfold down; rw [localizedRootLift_root]

private def descending (a d x : A) : RQ a d x →ₐ[K] newRing (K := K) a d x :=
  Ideal.Quotient.liftₐ _ (down a d x) (by
    change principalIdeal (algebraMap A (oldRing a d) x) ≤ RingHom.ker (down (K := K) a d x).toRingHom
    rw [Ideal.span_singleton_le_iff_mem]
    change down (K := K) a d x (algebraMap A (oldRing a d) x) = 0
    rw [down_base]
    change algebraMap (principalQuotient x) _ (principalQuotientMap K x x) = 0
    rw [principalQuotientMap_eq_zero, map_zero])

private theorem descending_π (a d x : A) (v : oldRing a d) :
    descending (K := K) a d x (π (K := K) a d x v) = down (K := K) a d x v := rfl

private def upBase (a d x : A) : principalQuotient x →ₐ[K] RQ a d x :=
  Ideal.Quotient.liftₐ _ ((π a d x).comp (Algebra.algHom K A (oldRing a d))) (by
    change principalIdeal x ≤ RingHom.ker ((π a d x).comp (Algebra.algHom K A (oldRing a d))).toRingHom
    rw [Ideal.span_singleton_le_iff_mem]
    exact principalQuotientMap_eq_zero (K := K) _)

private theorem upBase_π (a d x v : A) :
    upBase (K := K) a d x (principalQuotientMap K x v) =
      π (K := K) a d x (algebraMap A (oldRing a d) v) := rfl

private def ascending (a d x : A) : newRing (K := K) a d x →ₐ[K] RQ a d x :=
  localizedRootLift _ _ (upBase a d x) (π a d x (localizedRoot a d))
    (by rw [← map_pow, localizedRoot_sq, upBase_π])
    (by rw [upBase_π]; exact (localizedBase_isUnit a d).map (π a d x))

private theorem ascending_base (a d x : A) (v : principalQuotient x) :
    ascending (K := K) a d x (algebraMap (principalQuotient x) (newRing (K := K) a d x) v) =
      upBase (K := K) a d x v :=
  localizedRootLift_base _ _ (upBase a d x) _ _ _ v

private theorem ascending_root (a d x : A) :
    ascending (K := K) a d x (localizedRoot (principalQuotientMap K x a) (principalQuotientMap K x d)) =
      π (K := K) a d x (localizedRoot a d) :=
  localizedRootLift_root _ _ (upBase a d x) _ _ _

private theorem ascending_descending_π (a d x : A) :
    ((ascending (K := K) a d x).comp (descending a d x)).comp (π a d x) = π (K := K) a d x := by
  apply localizedRootAlgHom_ext
  · intro v
    change ascending (K := K) a d x
      (descending (K := K) a d x (π (K := K) a d x (algebraMap A (oldRing a d) v))) =
      π (K := K) a d x (algebraMap A (oldRing a d) v)
    rw [descending_π, down_base]
    exact (ascending_base a d x (principalQuotientMap K x v)).trans (upBase_π a d x v)
  · change ascending (K := K) a d x
      (descending (K := K) a d x (π (K := K) a d x (localizedRoot a d))) =
      π (K := K) a d x (localizedRoot a d)
    rw [descending_π, down_root, ascending_root]

/-- The affine double cover on the closed base section inherits the
same quadratic equation and localization after base specialization. -/
def localizedRootPrincipalQuotient (a d x : A) : RQ a d x ≃ₐ[K] newRing (K := K) a d x := by
  refine AlgEquiv.ofAlgHom (descending a d x) (ascending a d x) ?_ ?_
  · apply localizedRootAlgHom_ext
    · intro v
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective v
      change descending a d x (ascending a d x (algebraMap _ _ (principalQuotientMap K x u))) =
        algebraMap _ _ (principalQuotientMap K x u)
      rw [ascending_base, upBase_π, descending_π]
      exact down_base a d x u
    · change descending a d x (ascending a d x (localizedRoot _ _)) = _
      rw [ascending_root, descending_π]
      exact down_root a d x
  · apply AlgHom.ext
    intro v
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective v
    exact DFunLike.congr_fun (ascending_descending_π (K := K) a d x) u

#print axioms localizedRootPrincipalQuotient

end
end Mumford.QuadraticCover
