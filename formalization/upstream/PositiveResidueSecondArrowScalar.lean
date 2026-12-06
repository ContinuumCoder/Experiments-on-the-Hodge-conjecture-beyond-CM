import MumfordUpstream.PositiveSignedResidueShift

/-! Degreewise scalar compatibility of residue is preserved by positive
extension and by the passage to the genuine signed shift. -/

namespace MumfordUpstream.SignedResidueCochainSequence

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MumfordUpstream.PositiveCochainDerivedDirectImage

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C : Type*} [Category C] [Abelian C]
  (L K : CochainComplex C ℕ) (r : ∀ q : ℕ, L.X (q+1) ⟶ K.X q)
  (hr₀ : L.d 0 1 ≫ r 0 = 0)
  (hr : ∀ q, L.d (q+1) (q+2) ≫ r (q+1) = r q ≫ (-K.d q (q+1)))

private theorem positiveMap_comp {K L M : CochainComplex C ℕ} (f : K ⟶ L) (g : L ⟶ M) :
    positiveComplexMap (f ≫ g) = positiveComplexMap f ≫ positiveComplexMap g := by
  apply (CochainComplex.Plus.ι C).map_injective
  exact extendMap_comp f g _

theorem positiveResidueSecondArrow_comm (f : L ⟶ L) (g : K ⟶ K)
    (h : ∀ n : ℕ, f.f (n+1) ≫ r n = r n ≫ g.f n) :
    positiveComplexMap f ≫ (positiveComplexMap (residueMap L K r hr₀ hr) ≫ (positiveShiftedResidueIso K).inv) =
      (positiveComplexMap (residueMap L K r hr₀ hr) ≫ (positiveShiftedResidueIso K).inv) ≫
        (positiveComplexMap g)⟦(-1 : ℤ)⟧' := by
  let v := residueMap L K r hr₀ hr
  let t := positiveShiftedResidueIso K
  let m := positiveComplexMap (shiftedResidueEndomorphism K g)
  have hv : f ≫ v = v ≫ shiftedResidueEndomorphism K g := by
    apply HomologicalComplex.Hom.ext
    funext n
    cases n with
    | zero => simp only [HomologicalComplex.comp_f, show v.f 0 = 0 from rfl, comp_zero, zero_comp]
    | succ n => exact h n
  have hv' : positiveComplexMap f ≫ positiveComplexMap v = positiveComplexMap v ≫ m :=
    ((positiveMap_comp f v).symm.trans (congrArg positiveComplexMap hv)).trans (positiveMap_comp _ _)
  have ht : m ≫ t.inv = t.inv ≫ (positiveComplexMap g)⟦(-1 : ℤ)⟧' := by
    apply (cancel_mono t.hom).mp
    rw [Category.assoc,t.inv_hom_id,Category.comp_id,Category.assoc,positiveShiftedResidueIso_natural,
      t.inv_hom_id_assoc]
  rw [← Category.assoc,hv',Category.assoc,ht,Category.assoc]

#print axioms positiveResidueSecondArrow_comm

end
end MumfordUpstream.SignedResidueCochainSequence
