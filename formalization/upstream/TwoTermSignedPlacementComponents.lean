import MumfordUpstream.PositiveCochainShiftComponent
import MumfordUpstream.TwoTermSignedPushforward

/-! Coefficient readout for the inverse of the signed two-term
placement on the strict divisor. -/

namespace MumfordUpstream.TwoTermResidueSequence

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Mumford.TwoTermHypercohomology MumfordUpstream.PositiveCochainDerivedDirectImage

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  (P : C ⥤ D) [P.Additive] {A B : C} (d : A ⟶ B)

private abbrev K := P.mapCochainComplexPlus.obj (twoTerm d 4)
private abbrev e :=
  letI := shiftedTwoTermPushforward_isIso P d
  asIso (shiftedTwoTermPushforward P d)

private theorem pullInverseRead {E : Type*} [Category E] {X Y Z : E} (e : X ≅ Y)
    (p : Y ⟶ Z) (q : X ⟶ Z) (h : e.hom ≫ p = q) :
    e.inv ≫ q = p := by rw [← h,Iso.inv_hom_id_assoc]

theorem shiftedTwoTermPushforward_inv_f_four :
    (e P d).inv.hom.f 4 ≫ (plusCochainShiftComponentIso (K P d) (-1) 4).hom ≫
      P.map (twoTermPreviousTermIso d 4).hom =
    (twoTermPreviousTermIso (-P.map d) 5).hom := by
  let F := CochainComplex.Plus.ι D ⋙ HomologicalComplex.eval D (.up ℤ) 4
  let e₀ := F.mapIso (e P d)
  exact pullInverseRead e₀ _ _ (shiftedTwoTermPushforward_f_four P d)

theorem shiftedTwoTermPushforward_inv_f_five :
    (e P d).inv.hom.f 5 ≫ (plusCochainShiftComponentIso (K P d) (-1) 5).hom ≫
      P.map (twoTermLastTermIso d 4).hom =
    (twoTermLastTermIso (-P.map d) 5).hom := by
  let F := CochainComplex.Plus.ι D ⋙ HomologicalComplex.eval D (.up ℤ) 5
  let e₀ := F.mapIso (e P d)
  exact pullInverseRead e₀ _ _ (shiftedTwoTermPushforward_f_five P d)

#print axioms shiftedTwoTermPushforward_inv_f_four
#print axioms shiftedTwoTermPushforward_inv_f_five

end
end MumfordUpstream.TwoTermResidueSequence
