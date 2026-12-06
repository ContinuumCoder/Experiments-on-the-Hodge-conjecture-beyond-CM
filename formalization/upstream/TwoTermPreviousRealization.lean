import MumfordUpstream.TwoTermResidueSequence
import Mumford.TwoTermRealization

/-! The preceding component of a two-term realization equals its
specified coefficient under the canonical two-term identification. -/

namespace MumfordUpstream.TwoTermResidueSequence

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CochainComplex HomComplex HomologicalComplex
open Mumford.TwoTermHypercohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {C : Type*} [Category C] [Abelian C]

theorem twoTermPreviousRealization_f {A B : C} (f : A ⟶ B) (n : ℤ) (K : CochainComplex C ℤ)
    (a : A ⟶ K.X (n-1)) (b : B ⟶ K.X n)
    (h : a ≫ K.d (n-1) n = f ≫ b) (h' : b ≫ K.d n (n+1) = 0) :
    (toCochainComplex f n K a b h h').f (n-1) = (twoTermPreviousTermIso f n).hom ≫ a := by
  have hn : n - 1 + 1 = n := by omega
  dsimp only [toCochainComplex]
  erw [CochainComplex.mappingCone.desc_f _ _ _ _ _ _ hn]
  have hz : IsZero (((CochainComplex.singleFunctor C n).obj B).X (n-1)) :=
    isZero_single_obj_X (.up ℤ) n B (n-1) (by omega)
  let γ := Cocycle.fromSingleMk (p := n) (n := 0) b (by omega) (n+1) rfl h'
  have hγ : γ.homOf.f (n-1) = 0 := hz.eq_zero_of_src _
  erw [hγ,comp_zero,add_zero,Cochain.fromSingleMk_v]
  rw [twoTermPreviousTermIso_hom f n hn]
  let m := (CochainComplex.singleFunctor C n).map f
  change (Cochain.mk (F := CochainComplex.mappingCone m)
    (G := (CochainComplex.singleFunctor C n).obj A) (n := 1)
    (fun i j hij => HomologicalComplex.homotopyCofiber.fstX m i j hij)).v (n-1) n hn ≫ _ = _
  rw [Cochain.mk_v]
  simp only [HomologicalComplex.homotopyCofiber.fstX, Category.assoc]
  rfl

#print axioms twoTermPreviousRealization_f

end
end MumfordUpstream.TwoTermResidueSequence
