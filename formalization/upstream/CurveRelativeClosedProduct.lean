import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

/-! Closed subschemes of relative products as closed subschemes of
the corresponding absolute product. -/

namespace MumfordUpstream.CurveRelativeClosedProduct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

variable {S K : Scheme.{0}} (s : S ⟶ K) (T X : Over S)

private abbrev T₀ := Over.mk (T.hom ≫ s)
private abbrev X₀ := Over.mk (X.hom ≫ s)

/-- The map from the relative product to the absolute product. Its
closedness follows from the separated diagonal of the base. -/
def relativeToAbsoluteProduct : (T ⨯ X).left ⟶ (T₀ s T ⨯ X₀ s X).left :=
  (Over.prodLeftIsoPullback T X).hom ≫ pullback.mapDesc T.hom X.hom s ≫
    (Over.prodLeftIsoPullback (T₀ s T) (X₀ s X)).inv

instance [IsSeparated s] : IsClosedImmersion (relativeToAbsoluteProduct s T X) := by
  unfold relativeToAbsoluteProduct
  infer_instance

theorem relativeToAbsoluteProduct_fst :
    relativeToAbsoluteProduct s T X ≫ (prod.fst : T₀ s T ⨯ X₀ s X ⟶ T₀ s T).left =
      (prod.fst : T ⨯ X ⟶ T).left := by
  simp only [relativeToAbsoluteProduct, Category.assoc, Over.prodLeftIsoPullback_inv_fst,
    pullback.mapDesc, pullback.map, Category.comp_id]
  erw [pullback.lift_fst]
  exact Over.prodLeftIsoPullback_hom_fst T X

theorem relativeToAbsoluteProduct_snd :
    relativeToAbsoluteProduct s T X ≫ (prod.snd : T₀ s T ⨯ X₀ s X ⟶ X₀ s X).left =
      (prod.snd : T ⨯ X ⟶ X).left := by
  simp only [relativeToAbsoluteProduct, Category.assoc, Over.prodLeftIsoPullback_inv_snd,
    pullback.mapDesc, pullback.map, Category.comp_id]
  erw [pullback.lift_snd]
  exact Over.prodLeftIsoPullback_hom_snd T X

/-- A Hilbert family, presented by its relative ideal sheaf, has the
actual closed embedding needed to define its cycle in the product. -/
def familyClosedEmbedding (I : (T ⨯ X).left.IdealSheafData) :
    I.subscheme ⟶ (T₀ s T ⨯ X₀ s X).left :=
  I.subschemeι ≫ relativeToAbsoluteProduct s T X

instance [IsSeparated s] (I : (T ⨯ X).left.IdealSheafData) :
    IsClosedImmersion (familyClosedEmbedding s T X I) := by
  unfold familyClosedEmbedding
  infer_instance

#print axioms relativeToAbsoluteProduct_fst
#print axioms relativeToAbsoluteProduct_snd

end
end MumfordUpstream.CurveRelativeClosedProduct
