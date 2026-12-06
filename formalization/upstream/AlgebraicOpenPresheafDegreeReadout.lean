import MumfordUpstream.AlgebraicTruncationOpenCoefficients

/-! Reading a nonnegative degree of the integer-extended algebraic
de Rham presheaf commutes with restriction. -/

namespace MumfordUpstream.AlgebraicTruncationDerivedOpen

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private abbrev E := ComplexShape.embeddingUpIntGE 0
private theorem emb (q : ℕ) : E.f q = (q : ℤ) := by simp [E,ComplexShape.embeddingUpIntGE]

private abbrev D (X : Over complexBase) := Algebraic.Sheaves.deRhamPresheafOfComplexes X
private abbrev P (X : Over complexBase) := Algebraic.Sheaves.deRhamPresheafComplex X
private abbrev Z (X : Over complexBase) := Algebraic.Sheaves.deRhamPresheafComplexInt X
private abbrev readAt (X : Over complexBase) (q : ℕ) (U : X.left.Opensᵒᵖ) :=
  ((D X).obj U).extendXIso E (emb q)

def algebraicPresheafIntDegreeRead (X : Over complexBase) (q : ℕ) :
    (Z X).X (q : ℤ) ≅ (P X).X q :=
  NatIso.ofComponents (readAt X q) (by
    intro U V w
    change (extendMap ((D X).map w) E).f (q : ℤ) ≫ (readAt X q V).hom =
      (readAt X q U).hom ≫ ((D X).map w).f q
    rw [extendMap_f ((D X).map w) E (emb q)]
    change ((readAt X q U).hom ≫ ((D X).map w).f q ≫ (readAt X q V).inv) ≫
      (readAt X q V).hom = _
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id])

variable {X Y : Over complexBase} (j : X ⟶ Y)

theorem algebraicOpenPresheafPullbackInt_term_read (q : ℕ) :
    (OpenForms.presheafComplexPullbackInt j).f (q : ℤ) ≫
      (Sheaf.CochainPullback.directImagePresheaf j).map (algebraicPresheafIntDegreeRead X q).hom =
    (algebraicPresheafIntDegreeRead Y q).hom ≫
      (Sheaf.CochainPullback.presheafComplexPullback j).f q := by
  apply NatTrans.ext
  funext U
  let U' := (Opens.map j.left.base).op.obj U
  let m := (Algebraic.Sheaves.deRhamPresheafPullback j).app U
  change (extendMap m E).f (q : ℤ) ≫ (readAt X q U').hom =
    (readAt Y q U).hom ≫ m.f q
  rw [extendMap_f m E (emb q)]
  change ((readAt Y q U).hom ≫ m.f q ≫ (readAt X q U').inv) ≫ (readAt X q U').hom = _
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]

#print axioms algebraicOpenPresheafPullbackInt_term_read

end
end MumfordUpstream.AlgebraicTruncationDerivedOpen
