import MumfordUpstream.PositiveCochainShiftComponent
import MumfordUpstream.PositiveShortExactCochainSequence

/-! The signed residue cochain map has the usual coefficient map in
each positive degree, after removing the degree-one shift. -/

namespace MumfordUpstream.SignedResidueCochainSequence

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MumfordUpstream.PositiveCochainDerivedDirectImage

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

variable {C : Type*} [Category C] [Abelian C]
  {L K : CochainComplex C ℕ} (v : L ⟶ shiftedResidue K)

private abbrev E := ComplexShape.embeddingUpIntGE 0
private abbrev k (q : ℕ) := ((q+1 : ℕ) : ℤ)

private theorem extendComponentRead (q : ℕ) :
    (L.extendXIso E (show E.f (q+1) = k q by simp [E,ComplexShape.embeddingUpIntGE,k])).inv ≫
      (positiveComplexMap v).hom.f (k q) ≫ (positiveShiftedResidueTargetRead K q).hom =
      v.f (q+1) := by
  let h : E.f (q+1) = k q := by simp [E,ComplexShape.embeddingUpIntGE,k]
  let a := L.extendXIso E h
  let b := positiveShiftedResidueTargetRead K q
  change a.inv ≫ (extendMap v E).f (k q) ≫ b.hom = _
  rw [extendMap_f v E h]
  change a.inv ≫ (a.hom ≫ v.f (q+1) ≫ b.inv) ≫ b.hom = _
  simp only [Category.assoc,a.inv_hom_id_assoc,b.inv_hom_id]
  exact Category.comp_id _

theorem positiveSignedResidue_comp_read (q : ℕ) :
    (L.extendXIso E (show E.f (q+1) = k q by simp [E,ComplexShape.embeddingUpIntGE,k])).inv ≫
      (positiveComplexMap v ≫ (positiveShiftedResidueIso K).inv).hom.f (k q) ≫
      (plusCochainShiftComponentIso (positiveComplex K) (-1) (k q)).hom ≫
      (positiveShiftedResidueSourceRead K q).hom = v.f (q+1) := by
  let t := positiveShiftedResidueIso K
  let s := plusCochainShiftComponentIso (positiveComplex K) (-1) (k q)
  let a := positiveShiftedResidueSourceRead K q
  let b := positiveShiftedResidueTargetRead K q
  have hs : t.hom.hom.f (k q) ≫ b.hom = s.hom ≫ a.hom := by
    rw [positiveShiftedResidueIso_hom_f K q]
    change (s.hom ≫ a.hom ≫ b.inv) ≫ b.hom = _
    simp only [Category.assoc,b.inv_hom_id,Category.comp_id]
  have ht : t.inv.hom.f (k q) ≫ t.hom.hom.f (k q) = 𝟙 _ :=
    congrArg (fun m : positiveComplex (shiftedResidue K) ⟶ positiveComplex (shiftedResidue K) =>
      m.hom.f (k q)) t.inv_hom_id
  change _ ≫ ((positiveComplexMap v).hom.f (k q) ≫ t.inv.hom.f (k q)) ≫ s.hom ≫ a.hom = _
  simp only [Category.assoc]
  rw [← hs,← Category.assoc (t.inv.hom.f (k q)),ht,Category.id_comp]
  exact extendComponentRead v q

#print axioms positiveSignedResidue_comp_read

end
end MumfordUpstream.SignedResidueCochainSequence
