import MumfordUpstream.AlgebraicFirstFiltrationCochain

/-! Comparison on the original degree-one algebraic de Rham classes. -/

namespace MumfordUpstream.AlgebraicFirstFiltrationRepresentatives

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.Foundations.Scheme

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private abbrev C (X : Over ProjectiveSpace.complexBase) := Algebraic.Sheaves.ComplexSheaves X
private abbrev A (X : Over ProjectiveSpace.complexBase) := Algebraic.Sheaves.constantComplexSheaf X
private abbrev T (X : Over ProjectiveSpace.complexBase) := algebraicTruncationComplexInt X 1
private abbrev S (X : Over ProjectiveSpace.complexBase) := CochainComplex.singleFunctor (C X) 0

variable {X Y : Over ProjectiveSpace.complexBase} (f : X ⟶ Y)

private theorem derivedSinglePullback_eq :
    (OpenForms.derivedInverseImageConstantIso f).inv ≫
      ((Algebraic.Sheaves.inverseImage f).mapDerivedCategoryFactors.hom.app ((S Y).obj (A Y))) =
    DerivedCategory.Q.map (firstTruncationSinglePullback f) := by
  let G := Algebraic.Sheaves.inverseImage f
  let c := (Algebraic.Sheaves.inverseImageConstantIso f).inv
  let a := (G.mapDerivedCategorySingleFunctor 0).inv.app (A Y)
  let F := G.mapDerivedCategoryFactors.hom.app ((S Y).obj (A Y))
  let e := (G.mapCochainComplexSingleFunctor 0).inv.app (A Y)
  have ha : a ≫ F = DerivedCategory.Q.map e :=
    G.mapDerivedCategorySingleFunctor_inv_app_mapDerivedCategoryFactors_hom_app (A Y)
  change ((DerivedCategory.singleFunctor (C X) 0).map c ≫ a) ≫ F =
    DerivedCategory.Q.map ((S X).map c ≫ e)
  rw [Category.assoc, ha, Functor.map_comp]
  rfl

private theorem derivedRepresentative_pullback
    (u : A Y ⟶ (T Y).X 1) (hu : u ≫ (T Y).d 1 2 = 0) :
    let c := firstTruncationClosedMap Y u hu
    let G := Algebraic.Sheaves.inverseImage f
    let t := Algebraic.TruncatedPullback.algebraicTruncatedPullbackInt f 1
    (firstTruncationClosedMap X (firstTruncationRepresentativePullback f u)
      (firstTruncationRepresentativePullback_closed f u hu)).map DerivedCategory.Q =
    (OpenForms.derivedInverseImageConstantIso f).inv ≫
      (c.map DerivedCategory.Q).map G.mapDerivedCategory ≫
      (G.mapDerivedCategoryFactors.hom.app (T Y))⟦(1 : ℤ)⟧' ≫ (DerivedCategory.Q.map t)⟦(1 : ℤ)⟧' := by
  let c := firstTruncationClosedMap Y u hu
  let G := Algebraic.Sheaves.inverseImage f
  let t := Algebraic.TruncatedPullback.algebraicTruncatedPullbackInt f 1
  let F := G.mapHomologicalComplex (.up ℤ)
  let e := G.mapDerivedCategoryFactors.hom
  let QX := DerivedCategory.Q (C := C X)
  let QY := DerivedCategory.Q (C := C Y)
  let q := firstTruncationSinglePullback f
  have hn := ShiftedHom.map_naturality c e
  simp only [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_map] at hn
  have hm : (show ShiftedHom ((S X).obj (A X)) (T X) (1 : ℤ) from
      q ≫ c.map F ≫ t⟦(1 : ℤ)⟧').map QX = QX.map q ≫ (c.map F).map QX ≫ (QX.map t)⟦(1 : ℤ)⟧' := by
    let c' := (ShiftedHom.mk₀ (0 : ℤ) rfl q).comp (c.map F) (by decide : 1 + 0 = (1 : ℤ))
    have hpre := ShiftedHom.map_comp (ShiftedHom.mk₀ (0 : ℤ) rfl q) (c.map F)
      (by decide : 1 + 0 = (1 : ℤ)) QX
    have hpost := ShiftedHom.map_comp c' (ShiftedHom.mk₀ (0 : ℤ) rfl t)
      (by decide : 0 + 1 = (1 : ℤ)) QX
    have hpre' : c'.map QX = QX.map q ≫ (c.map F).map QX := by
      simpa only [c', ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp] using hpre
    calc
      _ = c'.map QX ≫ (QX.map t)⟦(1 : ℤ)⟧' := by
        simpa only [c', ShiftedHom.comp_mk₀, ShiftedHom.map_mk₀, ShiftedHom.mk₀_comp, Category.assoc] using hpost
      _ = _ := (congrArg (fun z => z ≫ (QX.map t)⟦(1 : ℤ)⟧') hpre').trans (Category.assoc _ _ _)
  change _ = (OpenForms.derivedInverseImageConstantIso f).inv ≫
    (c.map QY).map G.mapDerivedCategory ≫ (e.app (T Y))⟦(1 : ℤ)⟧' ≫ (QX.map t)⟦(1 : ℤ)⟧'
  rw [firstTruncationClosedMap_pullback f u hu, hm]
  let a := (OpenForms.derivedInverseImageConstantIso f).inv
  let d := (QX.map t)⟦(1 : ℤ)⟧'
  have hc : a ≫ e.app ((S Y).obj (A Y)) = QX.map q := derivedSinglePullback_eq f
  calc
    _ = (a ≫ e.app ((S Y).obj (A Y))) ≫ (c.map F).map QX ≫ d := by rw [hc]
    _ = a ≫ (e.app ((S Y).obj (A Y)) ≫ (c.map F).map QX) ≫ d := by simp only [Category.assoc]
    _ = _ := by
      have h := congrArg (fun u => a ≫ u ≫ d) hn.symm
      simpa only [Category.assoc] using h

/-- The representative comparison commutes with the actual cohomology
pullback, using the inclusion square for the original truncation. -/
theorem algebraicFirstFiltrationClass_pullback
    (u : A Y ⟶ (T Y).X 1) (hu : u ≫ (T Y).d 1 2 = 0) :
    OpenForms.algebraicDeRhamPullback f 1
      (algebraicTruncationClass Y 1 1 ((firstTruncationClosedMap Y u hu).map DerivedCategory.Q)) =
    algebraicTruncationClass X 1 1
      ((firstTruncationClosedMap X (firstTruncationRepresentativePullback f u)
        (firstTruncationRepresentativePullback_closed f u hu)).map DerivedCategory.Q) := by
  let c := firstTruncationClosedMap Y u hu
  let G := Algebraic.Sheaves.inverseImage f
  let F := G.mapHomologicalComplex (.up ℤ)
  let D := G.mapDerivedCategory
  let e := G.mapDerivedCategoryFactors.hom
  let QX := DerivedCategory.Q (C := C X)
  let QY := DerivedCategory.Q (C := C Y)
  let t := Algebraic.TruncatedPullback.algebraicTruncatedPullbackInt f 1
  let g := OpenForms.deRhamSheafPullbackInt f
  let iY := algebraicTruncationInclusionInt Y 1
  let iX := algebraicTruncationInclusionInt X 1
  let Sh := shiftFunctor (DerivedCategory (C X)) (1 : ℤ)
  let a := (OpenForms.derivedInverseImageConstantIso f).inv
  let cy := c.map QY
  have he := e.naturality iY
  change D.map (QY.map iY) ≫ e.app (Algebraic.Sheaves.algebraicDeRhamSheafComplexInt Y) =
    e.app (T Y) ≫ QX.map (F.map iY) at he
  have hi : D.map (QY.map iY) ≫ e.app (Algebraic.Sheaves.algebraicDeRhamSheafComplexInt Y) ≫ QX.map g =
      e.app (T Y) ≫ QX.map t ≫ QX.map iX := by
    rw [← Category.assoc, he, Category.assoc, ← QX.map_comp,
      ← Algebraic.TruncatedPullback.algebraicTruncatedPullbackInt_inclusion, QX.map_comp]
  have hi' : Sh.map (D.map (QY.map iY)) ≫ Sh.map (e.app (Algebraic.Sheaves.algebraicDeRhamSheafComplexInt Y)) ≫
      Sh.map (QX.map g) = Sh.map (e.app (T Y)) ≫ Sh.map (QX.map t) ≫ Sh.map (QX.map iX) := by
    simpa only [Functor.map_comp] using congrArg Sh.map hi
  let fy : ShiftedHom (QY.obj ((S Y).obj (A Y)))
      (QY.obj (Algebraic.Sheaves.algebraicDeRhamSheafComplexInt Y)) (1 : ℤ) := cy ≫ (QY.map iY)⟦(1 : ℤ)⟧'
  have hcy : fy.map D = cy.map D ≫ Sh.map (D.map (QY.map iY)) := by
    simpa only [ShiftedHom.comp_mk₀, ShiftedHom.map_mk₀] using
      (ShiftedHom.map_comp cy (ShiftedHom.mk₀ (0 : ℤ) rfl (QY.map iY)) (by decide : 0 + 1 = (1 : ℤ)) D)
  let ax := (firstTruncationClosedMap X (firstTruncationRepresentativePullback f u)
    (firstTruncationRepresentativePullback_closed f u hu)).map QX
  let Z := Algebraic.Sheaves.algebraicDeRhamSheafComplexInt Y
  change a ≫ D.map fy ≫ (D.commShiftIso (1 : ℤ)).hom.app (QY.obj Z) ≫ Sh.map (e.app Z ≫ QX.map g) =
    ax ≫ Sh.map (QX.map iX)
  have hx : ax = a ≫ cy.map D ≫ Sh.map (e.app (T Y)) ≫ Sh.map (QX.map t) :=
    derivedRepresentative_pullback f u hu
  calc
    _ = a ≫ fy.map D ≫ Sh.map (e.app Z ≫ QX.map g) := by
      simp only [ShiftedHom.map, Category.assoc, Z]
    _ = a ≫ cy.map D ≫ Sh.map (D.map (QY.map iY)) ≫ Sh.map (e.app Z) ≫ Sh.map (QX.map g) := by
      simp only [hcy, Functor.map_comp, Category.assoc]
    _ = _ := by
      rw [hi']
      simpa only [Category.assoc] using (congrArg (fun q => q ≫ Sh.map (QX.map iX)) hx).symm

#print axioms algebraicFirstFiltrationClass_pullback

end

end MumfordUpstream.AlgebraicFirstFiltrationRepresentatives
