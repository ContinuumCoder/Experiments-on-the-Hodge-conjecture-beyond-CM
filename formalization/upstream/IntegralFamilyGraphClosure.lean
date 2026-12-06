import OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
import OAI.AlgebraicGeometry.CycleClass.Geometric.StratumClosure
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

/-! The graph of a family with a locally closed parameter immersion
is an open subscheme of its integral graph closure. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.CycleClass.Geometric

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

private abbrev ComplexScheme := Over ProjectiveSpace.complexBase

/-- Changing the first factor of a product is a base change of
that map along the product projection. -/
theorem overProdMap_isPullback {T A Z : ComplexScheme} (i : T ⟶ A) :
    IsPullback (prod.map i (𝟙 Z)).left (prod.fst : T ⨯ Z ⟶ T).left
      (prod.fst : A ⨯ Z ⟶ A).left i.left := by
  let m := prod.map i (𝟙 Z)
  let p₁ : A ⨯ Z ⟶ A := prod.fst
  let p₂ : A ⨯ Z ⟶ Z := prod.snd
  let q₁ : T ⨯ Z ⟶ T := prod.fst
  let q₂ : T ⨯ Z ⟶ Z := prod.snd
  have h₁ : m.left ≫ p₁.left = q₁.left ≫ i.left :=
    congrArg Over.Hom.left (prod.map_fst i (𝟙 Z))
  have h₂ : m.left ≫ p₂.left = q₂.left :=
    congrArg Over.Hom.left ((prod.map_snd i (𝟙 Z)).trans (Category.comp_id _))
  have h : IsPullback (m.left ≫ p₂.left) q₁.left Z.hom (i.left ≫ A.hom) := by
    rw [h₂, i.w]
    exact (Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk q₁ q₂) (prodIsProd T Z)).flip
  exact h.of_right h₁
    (Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk p₁ p₂) (prodIsProd A Z)).flip

/-- Products with a fixed complex scheme preserve a locally closed
immersion of the parameter. -/
theorem overProdMap_isImmersion {T A Z : ComplexScheme} (i : T ⟶ A) (hi : IsImmersion i.left) :
    IsImmersion (prod.map i (𝟙 Z)).left :=
  MorphismProperty.of_isPullback (P := @IsImmersion) (overProdMap_isPullback i).flip hi

/-- The actual scheme-theoretic graph closure retains the entire graph
over the original parameter and carries both projections. -/
theorem exists_integral_familyGraphClosure {T A Z : ComplexScheme}
    [IsIntegral T.left] [IsNoetherian T.left] [IsSeparated Z.hom]
    (i : T ⟶ A) (f : T ⟶ Z) (hi : IsImmersion i.left) :
    ∃ (D : IrreducibleCloseds (A ⨯ Z).left)
      (j : T ⟶ Over.mk (GenericPoint.reducedSupportι D ≫ (A ⨯ Z).hom)),
      IsOpenImmersion j.left ∧
      j ≫ (Over.homMk (GenericPoint.reducedSupportι D) rfl : _ ⟶ A ⨯ Z) =
        Limits.prod.lift i f := by
  let k : T.left ⟶ pullback T.hom Z.hom :=
    pullback.lift (𝟙 T.left) f.left ((Category.id_comp _).trans f.w.symm)
  let q := pullback.lift (𝟙 T.left) f.left (Category.id_comp (f.left ≫ Z.hom))
  let e := pullback.congrHom f.w (rfl : Z.hom = Z.hom)
  have hk : k = q ≫ e.hom := by
    apply pullback.hom_ext <;> simp [k, q, e]
  let : IsClosedImmersion q := inferInstanceAs (IsClosedImmersion
    (pullback.lift (𝟙 T.left) f.left (Category.id_comp (f.left ≫ Z.hom))))
  let : IsClosedImmersion k := hk.symm ▸ inferInstanceAs (IsClosedImmersion (q ≫ e.hom))
  let l := pullback.map T.hom Z.hom A.hom Z.hom
    i.left (𝟙 _) (𝟙 _) ((Category.comp_id _).trans i.w.symm) (by simp)
  let : IsImmersion l := MorphismProperty.pullbackMap (P := @IsImmersion)
    hi (MorphismProperty.id_mem (W := @IsImmersion) _) i.w.symm (Category.id_comp Z.hom).symm
  let P := Over.prodLeftIsoPullback A Z
  let d : T.left ⟶ (A ⨯ Z).left := k ≫ l ≫ P.inv
  let : IsImmersion d := inferInstanceAs (IsImmersion (k ≫ l ≫ P.inv))
  let : QuasiCompact d := inferInstance
  have hA : d ≫ (prod.fst : A ⨯ Z ⟶ A).left = i.left := by
    change k ≫ l ≫ (Over.prodLeftIsoPullback A Z).inv ≫
      (prod.fst : A ⨯ Z ⟶ A).left = i.left
    rw [Over.prodLeftIsoPullback_inv_fst]
    simp [l, k, pullback.map] <;> exact Category.id_comp _
  have hZ : d ≫ (prod.snd : A ⨯ Z ⟶ Z).left = f.left := by
    change k ≫ l ≫ (Over.prodLeftIsoPullback A Z).inv ≫
      (prod.snd : A ⨯ Z ⟶ Z).left = f.left
    rw [Over.prodLeftIsoPullback_inv_snd]
    simp [l, k, pullback.map]
  have hBase : d ≫ (A ⨯ Z).hom = T.hom := by
    rw [← (prod.fst (X := A) (Y := Z)).w, ← Category.assoc, hA, i.w]
  let D := StratumClosure.integralImageClosure d
  let j₀ := StratumClosure.toReducedImageClosure d
  have hj₀ : j₀ ≫ GenericPoint.reducedSupportι D = d :=
    StratumClosure.toReducedImageClosure_inclusion d
  let W : ComplexScheme := Over.mk (GenericPoint.reducedSupportι D ≫ (A ⨯ Z).hom)
  let j : T ⟶ W := Over.homMk j₀ (by
    change j₀ ≫ GenericPoint.reducedSupportι D ≫ (A ⨯ Z).hom = T.hom
    rw [← Category.assoc, hj₀]
    exact hBase)
  let g : W ⟶ A ⨯ Z := Over.homMk (GenericPoint.reducedSupportι D) rfl
  have hD : (j ≫ g).left = d := hj₀
  refine ⟨D, j, inferInstanceAs (IsOpenImmersion j₀), ?_⟩
  apply Limits.prod.hom_ext
  · rw [prod.lift_fst]
    apply Over.OverMorphism.ext
    exact (congrArg (fun w => w ≫ (prod.fst : A ⨯ Z ⟶ A).left) hD).trans hA
  · rw [prod.lift_snd]
    apply Over.OverMorphism.ext
    exact (congrArg (fun w => w ≫ (prod.snd : A ⨯ Z ⟶ Z).left) hD).trans hZ

#print axioms exists_integral_familyGraphClosure
#print axioms overProdMap_isImmersion

end
end Mumford.Betti
