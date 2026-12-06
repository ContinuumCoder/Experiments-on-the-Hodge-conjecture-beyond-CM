import MumfordUpstream.TwoTermInitialProjection
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-! Place a two-term differential in degrees four and five after an
additive pushforward and the residue shift. -/

namespace MumfordUpstream.TwoTermResidueSequence

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Mumford.TwoTermHypercohomology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  (P : C ⥤ D) [P.Additive] {A B : C} (d : A ⟶ B)

private abbrev K := twoTerm d 4
private abbrev L := P.mapCochainComplexPlus.obj (K d)
private abbrev J := (L P d)⟦(-1 : ℤ)⟧
private abbrev S := (L P d).obj⟦(-1 : ℤ)⟧

private def underlyingShift : (J P d).obj ≅ S P d :=
  ((CochainComplex.Plus.ι D).commShiftIso (-1 : ℤ)).app (L P d)

private theorem shiftedTwoTerm_isStrictlyGE : (J P d).obj.IsStrictlyGE 4 := by
  have hK : (K d).obj.IsStrictlyGE 3 := by
    exact CochainComplex.isStrictlyGE_mappingCone ((CochainComplex.singleFunctor C 4).map d) 4 4 3
  let : (L P d).obj.IsStrictlyGE 3 := by
    apply (CochainComplex.isStrictlyGE_iff _ _).mpr
    intro i hi
    change IsZero (P.obj ((K d).obj.X i))
    have hz := (CochainComplex.isStrictlyGE_iff _ _).mp hK i hi
    rw [IsZero.iff_id_eq_zero] at hz ⊢
    exact (P.map_id _).symm.trans ((congrArg P.map hz).trans (P.map_zero _ _))
  let : CochainComplex.IsStrictlyGE (S P d) 4 :=
    (L P d).obj.isStrictlyGE_shift 3 (-1 : ℤ) 4 (by decide)
  exact CochainComplex.isStrictlyGE_of_iso (underlyingShift P d).symm 4

private def rawPrevIso : (S P d).X 4 ≅ P.obj A := by
  change P.obj ((K d).obj.X (4 - 1)) ≅ P.obj A
  exact P.mapIso (twoTermPreviousTermIso d 4)

private def rawLastIso : (S P d).X 5 ≅ P.obj B := by
  change P.obj ((K d).obj.X 4) ≅ P.obj B
  exact P.mapIso (twoTermLastTermIso d 4)

private theorem rawShiftedTwoTerm_comm :
    (rawPrevIso P d).hom ≫ (-P.map d) = (S P d).d 4 5 ≫ (rawLastIso P d).hom := by
  change P.map (twoTermPreviousTermIso d 4).hom ≫ (-P.map d) =
    ((-1 : ℤ).negOnePow • P.map ((K d).obj.d 3 4)) ≫ P.map (twoTermLastTermIso d 4).hom
  have hsign : (-1 : ℤ).negOnePow = -1 := by decide
  simp only [hsign,Units.neg_smul,one_smul,
    Preadditive.comp_neg,Preadditive.neg_comp,← P.map_comp]
  exact congrArg (fun k => -P.map k) (twoTerm_d_comp_last d 4).symm

/-- The negative sign on the strict divisor is the sign of the shift
by minus one on the actual pushed-forward complex. -/
def shiftedTwoTermPushforward :
    J P d ⟶ twoTerm (-P.map d) 5 := by
  let : (J P d).obj.IsStrictlyGE (5 - 1) := shiftedTwoTerm_isStrictlyGE P d
  let s := (underlyingShift P d).hom
  apply initialTwoTermProjection (J P d) 5
    (s.f 4 ≫ (rawPrevIso P d).hom) (s.f 5 ≫ (rawLastIso P d).hom)
  rw [Category.assoc,rawShiftedTwoTerm_comm,← Category.assoc,s.comm 4 5,Category.assoc]
  rfl

theorem shiftedTwoTermPushforward_isIso :
    IsIso (shiftedTwoTermPushforward P d) := by
  let p := shiftedTwoTermPushforward P d
  let I := CochainComplex.Plus.ι D
  have h (k : ℤ) : IsIso ((I.map p).f k) := by
    by_cases hk : k = 4 ∨ k = 5
    · let : (J P d).obj.IsStrictlyGE (5 - 1) := shiftedTwoTerm_isStrictlyGE P d
      change IsIso (p.hom.f k)
      unfold p shiftedTwoTermPushforward
      apply initialTwoTermProjection_f_isIso
      simpa only [show (5 : ℤ) - 1 = 4 by decide] using hk
    · have h4 : k ≠ 4 := fun h' => hk (.inl h')
      have h5 : k ≠ 5 := fun h' => hk (.inr h')
      have hprev : k + (-1) ≠ 4 - 1 := by omega
      have hlast : k + (-1) ≠ (4 : ℤ) := by omega
      have hr₄ : (ComplexShape.up ℤ).Rel (4-1) 4 := by decide
      have hr₅ : (ComplexShape.up ℤ).Rel (5-1) 5 := by decide
      have hK : IsZero ((K d).obj.X (k + (-1))) :=
        (isZero_double_X d hr₄ (k + (-1)) hprev hlast).of_iso
          ((HomologicalComplex.eval C (.up ℤ) (k + (-1))).mapIso (twoTermDoubleIso d 4).symm)
      have hS : IsZero ((S P d).X k) := P.map_isZero hK
      have hJ : IsZero ((J P d).obj.X k) :=
        hS.of_iso ((HomologicalComplex.eval D (.up ℤ) k).mapIso (underlyingShift P d))
      have hT : IsZero ((twoTerm (-P.map d) 5).obj.X k) :=
        (isZero_double_X (-P.map d) hr₅ k h4 h5).of_iso
          ((HomologicalComplex.eval D (.up ℤ) k).mapIso (twoTermDoubleIso (-P.map d) 5).symm)
      exact hJ.isIso hT _
  letI : ∀ k, IsIso ((I.map p).f k) := h
  letI : IsIso (I.map p) := HomologicalComplex.Hom.isIso_of_components (I.map p)
  exact isIso_of_reflects_iso p I

theorem shiftedTwoTermPushforward_f_four :
    (shiftedTwoTermPushforward P d).hom.f 4 ≫ (twoTermPreviousTermIso (-P.map d) 5).hom =
      (((CochainComplex.Plus.ι D).commShiftIso (-1 : ℤ)).app (L P d)).hom.f 4 ≫
        P.map (twoTermPreviousTermIso d 4).hom := by
  let : (J P d).obj.IsStrictlyGE (5 - 1) := shiftedTwoTerm_isStrictlyGE P d
  unfold shiftedTwoTermPushforward
  exact initialTwoTermProjection_f_previous _ 5 _ _ _

theorem shiftedTwoTermPushforward_f_five :
    (shiftedTwoTermPushforward P d).hom.f 5 ≫ (twoTermLastTermIso (-P.map d) 5).hom =
      (((CochainComplex.Plus.ι D).commShiftIso (-1 : ℤ)).app (L P d)).hom.f 5 ≫
        P.map (twoTermLastTermIso d 4).hom := by
  let : (J P d).obj.IsStrictlyGE (5 - 1) := shiftedTwoTerm_isStrictlyGE P d
  unfold shiftedTwoTermPushforward
  exact initialTwoTermProjection_f_last _ 5 _ _ _

#print axioms shiftedTwoTermPushforward
#print axioms shiftedTwoTermPushforward_isIso
#print axioms shiftedTwoTermPushforward_f_four
#print axioms shiftedTwoTermPushforward_f_five

end
end MumfordUpstream.TwoTermResidueSequence
