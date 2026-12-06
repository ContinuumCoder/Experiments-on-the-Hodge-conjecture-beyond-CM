import Mathlib.Algebra.Homology.HomologicalComplex

/-! A scalar action restricts to a cochain subcomplex when each component
of the inclusion is a monomorphism and respects the proposed action. -/

namespace MumfordUpstream.SheafStalkwiseSubcomplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex

noncomputable section

variable {C : Type*} [Category C] [HasZeroMorphisms C]
  {L K : CochainComplex C ℕ} (j : L ⟶ K) [∀ q, Mono (j.f q)]
  (s : K ⟶ K) (t : ∀ q, L.X q ⟶ L.X q)
  (h : ∀ q, t q ≫ j.f q = j.f q ≫ s.f q)

def subcomplexScalar : L ⟶ L where
  f := t
  comm' q r _ := by
    apply (cancel_mono (j.f r)).mp
    calc
      _ = t q ≫ (L.d q r ≫ j.f r) := Category.assoc _ _ _
      _ = t q ≫ (j.f q ≫ K.d q r) := congrArg (t q ≫ ·) (j.comm q r).symm
      _ = (j.f q ≫ s.f q) ≫ K.d q r := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ K.d q r) (h q))
      _ = j.f q ≫ K.d q r ≫ s.f r := (Category.assoc _ _ _).trans (congrArg (j.f q ≫ ·) (s.comm q r))
      _ = L.d q r ≫ j.f r ≫ s.f r := (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ s.f r) (j.comm q r)).trans (Category.assoc _ _ _))
      _ = _ := (congrArg (L.d q r ≫ ·) (h r).symm).trans (Category.assoc _ _ _).symm

theorem subcomplexScalar_comm : subcomplexScalar j s t h ≫ j = j ≫ s := by
  ext q
  exact h q

#print axioms subcomplexScalar_comm

end
end MumfordUpstream.SheafStalkwiseSubcomplex
