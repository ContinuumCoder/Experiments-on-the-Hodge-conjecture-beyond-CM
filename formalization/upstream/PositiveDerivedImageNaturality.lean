import MumfordUpstream.PositiveCochainDerivedDirectImage

/-! The derived image comparison retains the actual compositions with
maps before and after the original nonnegative cochain morphism. -/

namespace MumfordUpstream.PositiveCochainDerivedDirectImage

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open OAI.Algebra.Homology.MapExtend.HomologicalComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

variable {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]
  (P : A ⥤ B) [P.Additive]

private abbrev E := ComplexShape.embeddingUpIntGE 0
private abbrev Q := DerivedCategory.Plus.Q (C := B)
private abbrev Q₀ := DerivedCategory.Plus.Q (C := A)
private abbrev F := P.mapHomologicalComplex (.up ℕ)
private abbrev R := P.rightDerivedFunctorPlus
private abbrev p := P.mapCochainComplexPlus

theorem positiveCochainToRightDerivedPushforward_precomp
    {K K' : CochainComplex B ℕ} {L : CochainComplex A ℕ}
    (a : K ⟶ K') (b : K' ⟶ (F P).obj L) :
    (Q (B := B)).map (positiveComplexMap a) ≫ positiveCochainToRightDerivedPushforward P K' L b =
      positiveCochainToRightDerivedPushforward P K L (a ≫ b) := by
  let e := mapExtendCanonicalIso P L E
  let f : positiveComplex K' ⟶ (p P).obj (positiveComplex L) := ⟨extendMap b E ≫ e.inv⟩
  let g : positiveComplex K ⟶ (p P).obj (positiveComplex L) := ⟨extendMap (a ≫ b) E ≫ e.inv⟩
  let q := Q (B := B)
  change q.map (positiveComplexMap a) ≫ q.map f ≫ _ = q.map g ≫ _
  rw [← q.map_comp_assoc]
  apply congrArg (fun z => q.map z ≫ P.rightDerivedFunctorPlusUnit.app (positiveComplex L))
  apply (CochainComplex.Plus.ι B).map_injective
  change extendMap a E ≫ extendMap b E ≫ e.inv = extendMap (a ≫ b) E ≫ e.inv
  rw [extendMap_comp, Category.assoc]

theorem positiveCochainToRightDerivedPushforward_postcomp
    {K : CochainComplex B ℕ} {L L' : CochainComplex A ℕ}
    (a : K ⟶ (F P).obj L) (b : L ⟶ L') :
    positiveCochainToRightDerivedPushforward P K L a ≫ (R P).map ((Q₀ (A := A)).map (positiveComplexMap b)) =
      positiveCochainToRightDerivedPushforward P K L' (a ≫ (F P).map b) := by
  let e := mapExtendCanonicalIso P L E
  let e' := mapExtendCanonicalIso P L' E
  let f : positiveComplex K ⟶ (p P).obj (positiveComplex L) := ⟨extendMap a E ≫ e.inv⟩
  let g : positiveComplex K ⟶ (p P).obj (positiveComplex L') := ⟨extendMap (a ≫ (F P).map b) E ≫ e'.inv⟩
  let v := positiveComplexMap b
  let u := P.rightDerivedFunctorPlusUnit
  let q := Q (B := B)
  have h : (u.app (positiveComplex L)) ≫ (R P).map ((Q₀ (A := A)).map v) =
      q.map ((p P).map v) ≫ u.app (positiveComplex L') := (u.naturality v).symm
  change (q.map f ≫ u.app (positiveComplex L)) ≫ _ = q.map g ≫ u.app (positiveComplex L')
  rw [Category.assoc, h, ← q.map_comp_assoc]
  apply congrArg (fun z => q.map z ≫ u.app (positiveComplex L'))
  apply (CochainComplex.Plus.ι B).map_injective
  have hn := mapExtendCanonicalIso_naturality P L E b
  let k := ((p P).map v).hom
  have hb : e.inv ≫ k = extendMap ((F P).map b) E ≫ e'.inv := by
    apply (cancel_mono e'.hom).mp
    rw [Category.assoc (extendMap ((F P).map b) E),e'.inv_hom_id,Category.comp_id]
    have he : k ≫ e'.hom = e.hom ≫ extendMap ((F P).map b) E := hn
    calc
      _ = e.inv ≫ (k ≫ e'.hom) := Category.assoc _ _ _
      _ = e.inv ≫ (e.hom ≫ extendMap ((F P).map b) E) := congrArg (e.inv ≫ ·) he
      _ = _ := e.inv_hom_id_assoc _
  change (extendMap a E ≫ e.inv) ≫ k = extendMap (a ≫ (F P).map b) E ≫ e'.inv
  rw [Category.assoc,hb,extendMap_comp,Category.assoc]

#print axioms positiveCochainToRightDerivedPushforward_precomp
#print axioms positiveCochainToRightDerivedPushforward_postcomp

end
end MumfordUpstream.PositiveCochainDerivedDirectImage
