import MumfordUpstream.AlgebraicFirstFiltrationPullback

/-! The representative-level comparison holds in the actual cochain category. -/

namespace MumfordUpstream.AlgebraicFirstFiltrationRepresentatives

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.Foundations.Scheme

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev C (X : Over ProjectiveSpace.complexBase) := Algebraic.Sheaves.ComplexSheaves X
private abbrev A (X : Over ProjectiveSpace.complexBase) := Algebraic.Sheaves.constantComplexSheaf X
private abbrev T (X : Over ProjectiveSpace.complexBase) := algebraicTruncationComplexInt X 1
private abbrev S (X : Over ProjectiveSpace.complexBase) := CochainComplex.singleFunctor (C X) 0

variable {X Y : Over ProjectiveSpace.complexBase} (f : X ⟶ Y)

theorem firstTruncationClosedMap_f_zero (X : Over ProjectiveSpace.complexBase)
    (u : A X ⟶ (T X).X 1) (hu : u ≫ (T X).d 1 2 = 0) :
    (firstTruncationClosedMap X u hu).f 0 =
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (A X)).hom ≫ u ≫
        ((T X).shiftFunctorObjXIso 1 0 1 rfl).inv := by
  let a := Cocycle.fromSingleMk u (by decide : (0 : ℤ) + 1 = 1) 2 (by decide) hu
  change (a.1.rightShift 1 0 (by decide)).v 0 0 (by decide) = _
  rw [Cochain.rightShift_v _ 1 0 (by decide) 0 0 (by decide) 1 (by decide)]
  change (Cochain.fromSingleMk u (by decide : (0 : ℤ) + 1 = 1)).v 0 1 (by decide) ≫ _ = _
  rw [Cochain.fromSingleMk_v, Category.assoc]

/-- The constant-coefficient comparison on the single complexes, before
passing to the derived category. -/
def firstTruncationSinglePullback : (S X).obj (A X) ⟶
    ((Algebraic.Sheaves.inverseImage f).mapHomologicalComplex (.up ℤ)).obj ((S Y).obj (A Y)) :=
  (S X).map (Algebraic.Sheaves.inverseImageConstantIso f).inv ≫
    (((Algebraic.Sheaves.inverseImage f).mapCochainComplexSingleFunctor 0).inv.app (A Y))

/-- Actual pullback of a closed degree-one representative is computed by
applying the inverse image and the filtered cochain map. -/
theorem firstTruncationClosedMap_pullback (u : A Y ⟶ (T Y).X 1) (hu : u ≫ (T Y).d 1 2 = 0) :
    firstTruncationClosedMap X (firstTruncationRepresentativePullback f u)
      (firstTruncationRepresentativePullback_closed f u hu) =
    firstTruncationSinglePullback f ≫
      (firstTruncationClosedMap Y u hu).map ((Algebraic.Sheaves.inverseImage f).mapHomologicalComplex (.up ℤ)) ≫
      (Algebraic.TruncatedPullback.algebraicTruncatedPullbackInt f 1)⟦(1 : ℤ)⟧' := by
  let G := Algebraic.Sheaves.inverseImage f
  let α := (Algebraic.Sheaves.inverseImageConstantIso f).inv
  let t := Algebraic.TruncatedPullback.algebraicTruncatedPullbackInt f 1
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i = 0
  · subst i
    rw [firstTruncationClosedMap_f_zero]
    change _ = (((S X).map α).f 0 ≫ ((G.mapCochainComplexSingleFunctor 0).inv.app (A Y)).f 0) ≫
      (G.map ((firstTruncationClosedMap Y u hu).f 0) ≫ 𝟙 _) ≫ t.f 1
    rw [firstTruncationClosedMap_f_zero]
    change _ = (((HomologicalComplex.single (C X) (.up ℤ) 0).map α).f 0 ≫ _) ≫ _
    rw [HomologicalComplex.single_map_f_self]
    rw [show ((G.mapCochainComplexSingleFunctor 0).inv.app (A Y)).f 0 =
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (G.obj (A Y))).hom ≫
        G.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (A Y)).inv from
      HomologicalComplex.singleMapHomologicalComplex_inv_app_self G (.up ℤ) 0 (A Y)]
    let e := HomologicalComplex.singleObjXSelf (.up ℤ) 0 (A Y)
    have hCancel : G.map e.inv ≫ G.map e.hom = 𝟙 (G.obj (A Y)) := by
      rw [← G.map_comp, e.inv_hom_id, G.map_id]
    have hCancel' (v : G.obj (A Y) ⟶ (T X).X 1) : G.map e.inv ≫ G.map e.hom ≫ v = v := by
      rw [← Category.assoc, hCancel, Category.id_comp]
    have hX : ((T X).shiftFunctorObjXIso 1 0 1 rfl).inv = 𝟙 ((T X).X 1) := rfl
    have hY : ((T Y).shiftFunctorObjXIso 1 0 1 rfl).inv = 𝟙 ((T Y).X 1) := rfl
    simp only [hX, hY, firstTruncationRepresentativePullback, Category.assoc, G.map_comp,
      Category.comp_id]
    let eX := HomologicalComplex.singleObjXSelf (.up ℤ) 0 (A X)
    let eG := HomologicalComplex.singleObjXSelf (.up ℤ) 0 (G.obj (A Y))
    change eX.hom ≫ α ≫ G.map u ≫ t.f 1 =
      eX.hom ≫ α ≫ eG.inv ≫ eG.hom ≫ G.map e.inv ≫ G.map e.hom ≫ G.map u ≫ t.f 1
    rw [eG.inv_hom_id_assoc, hCancel']
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (A X) i hi).eq_of_src _ _

#print axioms firstTruncationClosedMap_pullback

end

end MumfordUpstream.AlgebraicFirstFiltrationRepresentatives
