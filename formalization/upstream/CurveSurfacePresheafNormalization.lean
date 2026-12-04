import MumfordUpstream.CurveSurfacePresheafComplex
import MumfordUpstream.CurveSurfaceBettiPresheaf

/-! The extended and shifted presheaf maps give the original ordinary
Betti coefficient map in every parameter open. -/

namespace MumfordUpstream.CurveSurfacePresheafNormalization

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex Functor
open Mumford.FiberBettiStalk
open MumfordUpstream.CurveBettiCochainModel MumfordUpstream.CurveSurfaceBettiPresheaf
open MumfordUpstream.CurveSurfacePresheafComplex MumfordUpstream.CurveSurfaceOpenCochainSquare
open MumfordUpstream.FiniteCoverCochainTrace
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.Representatives

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev R := ModuleCat.{0} ℚ
private abbrev K := Basic.singularCochains Q
private abbrev e := ComplexShape.embeddingUpNat
private abbrev k := (-4 : ℤ)
private abbrev H := HomologicalComplex.homologyFunctor R (.up ℤ) 4
private abbrev Kp (S : TopCat.{0}) := CochainComplex (S.Presheaf R) ℤ
private abbrev Ev {S : TopCat.{0}} (U : Opens S) := Stalk.presheafSectionFunctor (R := ℚ) U
local instance {S : TopCat.{0}} (U : Opens S) : (Ev U).Additive where
  map_add := rfl
local instance {S : TopCat.{0}} (U : Opens S) : (Ev U).PreservesZeroMorphisms where
  map_zero _ _ := rfl
private abbrev EvZ {S : TopCat.{0}} (U : Opens S) := (Ev U).mapHomologicalComplex (.up ℤ)
private def restriction {S : TopCat.{0}} {U V : Opens S} (a : U ⟶ V) : Ev V ⟶ Ev U :=
  (evaluation (Opens S)ᵒᵖ R).map a.op
private abbrev termRestriction {S : TopCat.{0}} {U V : Opens S} (a : U ⟶ V) : EvZ V ⟶ EvZ U :=
  (restriction a).mapHomologicalComplex (.up ℤ)

private def evalIso {S : TopCat.{0}} (L : Kp S) (U : Opens S) :
    ((EvZ U).obj L).homology 4 ≅ (L.homology 4).obj (op U) := (L.sc 4).mapHomologyIso (Ev U)

private theorem evalIso_hom_naturality {S : TopCat.{0}} {L M : Kp S} (u : L ⟶ M) (U : Opens S) :
    H.map ((EvZ U).map u) ≫ (evalIso M U).hom = (evalIso L U).hom ≫ (homologyMap u 4).app (op U) :=
  ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ _ 4).map u) (Ev U)

private theorem evalIso_restriction {S : TopCat.{0}} (L : Kp S) {U V : Opens S} (a : U ⟶ V) :
    H.map ((termRestriction a).app L) ≫ (evalIso L U).hom =
      (evalIso L V).hom ≫ (L.homology 4).map a.op := by
  change ShortComplex.homologyMap ((L.sc (4 : ℤ)).mapNatTrans (restriction a)) ≫ _ = _
  rw [ShortComplex.homologyMap_mapNatTrans]
  simp only [evalIso, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

variable {X S : TopCat.{0}} (f : X ⟶ S)

private abbrev L := (bettiPresheafComplex f).extend e
private abbrev G (U : Opens S) := K (TopCat.of ((Opens.map f).obj U))
private def evExt (U : Opens S) : (EvZ U).obj (L f) ≅ (G f U).extend e :=
  mapExtendCanonicalIso (Ev U) (bettiPresheafComplex f) e
private def evShift (U : Opens S) : (EvZ U).obj ((L f)⟦k⟧) ≅ ((G f U).extend e)⟦k⟧ :=
  ((EvZ U).commShiftIso k).app (L f) ≪≫ (shiftFunctor _ k).mapIso (evExt f U)
private abbrev extHomIso (U : Opens S) (n : ℕ) :=
  (G f U).extendHomologyIso e (rfl : e.f n = (n : ℤ))
private abbrev shiftHomIso (U : Opens S) :=
  ((HomologicalComplex.homologyFunctor R (.up ℤ) 0).shiftIso k 4 0 (by decide)).app ((G f U).extend e)

private abbrev β (U : Opens S) := (H.mapIso (evExt f U)) ≪≫ extHomIso f U 4
private abbrev α (U : Opens S) := (H.mapIso (evShift f U)) ≪≫ shiftHomIso f U ≪≫ extHomIso f U 0

private abbrev j {U V : Opens S} (a : U ⟶ V) :=
  Functor.singularPullback Q ((Opens.toTopCat X).map ((Opens.map f).map a))

private theorem evExt_restrict {U V : Opens S} (a : U ⟶ V) :
    (termRestriction a).app (L f) ≫ (evExt f U).hom = (evExt f V).hom ≫ extendMap (j f a) e :=
  mapExtendCanonicalIso_natTrans (Ev V) (bettiPresheafComplex f) e (restriction a)

private theorem evShift_restrict {U V : Opens S} (a : U ⟶ V) :
    (termRestriction a).app ((L f)⟦k⟧) ≫ (evShift f U).hom =
      (evShift f V).hom ≫ (shiftFunctor _ k).map (extendMap (j f a) e) := by
  let u := ((((EvZ U).commShiftIso k).app (L f)))
  let v := ((((EvZ V).commShiftIso k).app (L f)))
  have h := NatTrans.shift_app_comm (termRestriction a) k (L f)
  change v.hom ≫ (shiftFunctor _ k).map ((termRestriction a).app (L f)) =
    (termRestriction a).app ((L f)⟦k⟧) ≫ u.hom at h
  change (termRestriction a).app ((L f)⟦k⟧) ≫ u.hom ≫ (shiftFunctor _ k).map (evExt f U).hom =
    (v.hom ≫ (shiftFunctor _ k).map (evExt f V).hom) ≫ (shiftFunctor _ k).map (extendMap (j f a) e)
  rw [← Category.assoc, ← h, Category.assoc, ← Functor.map_comp, evExt_restrict,
    Functor.map_comp, Category.assoc]

private theorem beta_restrict {U V : Opens S} (a : U ⟶ V) :
    H.map ((termRestriction a).app (L f)) ≫ (β f U).hom = (β f V).hom ≫ homologyMap (j f a) 4 := by
  change H.map ((termRestriction a).app (L f)) ≫ H.map (evExt f U).hom ≫ (extHomIso f U 4).hom =
    (H.map (evExt f V).hom ≫ (extHomIso f V 4).hom) ≫ homologyMap (j f a) 4
  rw [← H.map_comp_assoc, evExt_restrict, H.map_comp, Category.assoc, Category.assoc]
  exact congrArg (fun v => H.map (evExt f V).hom ≫ v)
    (extendHomologyIso_hom_naturality (j f a) e (rfl : e.f 4 = (4 : ℤ)))

private theorem alpha_restrict {U V : Opens S} (a : U ⟶ V) :
    H.map ((termRestriction a).app ((L f)⟦k⟧)) ≫ (α f U).hom =
      (α f V).hom ≫ homologyMap (j f a) 0 := by
  change H.map ((termRestriction a).app ((L f)⟦k⟧)) ≫ H.map (evShift f U).hom ≫
    (shiftHomIso f U).hom ≫ (extHomIso f U 0).hom =
    (H.map (evShift f V).hom ≫ ((shiftHomIso f V).hom ≫ (extHomIso f V 0).hom)) ≫ homologyMap (j f a) 0
  have hσ : H.map ((shiftFunctor _ k).map (extendMap (j f a) e)) ≫ (shiftHomIso f U).hom =
      (shiftHomIso f V).hom ≫ homologyMap (extendMap (j f a) e) 0 :=
    ((HomologicalComplex.homologyFunctor R (.up ℤ) 0).shiftIso k 4 0 (by decide)).hom.naturality
      (extendMap (j f a) e)
  rw [← H.map_comp_assoc, evShift_restrict, H.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hσ]
  exact congrArg (fun v => H.map (evShift f V).hom ≫ (shiftHomIso f V).hom ≫ v)
    (extendHomologyIso_hom_naturality (j f a) e (rfl : e.f 0 = (0 : ℤ)))

/-- The target comparison returns the ordinary cohomology presheaf in
degree four, with its literal restrictions. -/
def targetBettiPresheafIso : (L f).homology 4 ≅ fiberBettiPresheaf f 4 :=
  NatIso.ofComponents (fun U => (evalIso (L f) U.unop).symm ≪≫ β f U.unop) (fun {U V} a => by
    change ((L f).homology 4).map a ≫ ((evalIso (L f) V.unop).inv ≫ (β f V.unop).hom) =
      ((evalIso (L f) U.unop).inv ≫ (β f U.unop).hom) ≫ homologyMap (j f a.unop) 4
    rw [← cancel_epi (evalIso (L f) U.unop).hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    have h : H.map ((termRestriction a.unop).app (L f)) ≫ (evalIso (L f) V.unop).hom =
        (evalIso (L f) U.unop).hom ≫ ((L f).homology 4).map a := evalIso_restriction (L f) a.unop
    rw [← reassoc_of% h, Iso.hom_inv_id_assoc]
    exact beta_restrict f a.unop)

/-- The source degree-four homology of the shifted model is the ordinary
degree-zero cohomology presheaf of the covering curve. -/
def sourceBettiPresheafIso : ((L f)⟦k⟧).homology 4 ≅ fiberBettiPresheaf f 0 :=
  NatIso.ofComponents (fun U => (evalIso ((L f)⟦k⟧) U.unop).symm ≪≫ α f U.unop) (fun {U V} a => by
    change (((L f)⟦k⟧).homology 4).map a ≫ ((evalIso ((L f)⟦k⟧) V.unop).inv ≫ (α f V.unop).hom) =
      ((evalIso ((L f)⟦k⟧) U.unop).inv ≫ (α f U.unop).hom) ≫ homologyMap (j f a.unop) 0
    rw [← cancel_epi (evalIso ((L f)⟦k⟧) U.unop).hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    let Ls := (L f)⟦k⟧
    have h : H.map ((termRestriction a.unop).app Ls) ≫ (evalIso Ls V.unop).hom =
        (evalIso Ls U.unop).hom ≫ (Ls.homology 4).map a := evalIso_restriction Ls a.unop
    rw [← reassoc_of% h, Iso.hom_inv_id_assoc]
    exact alpha_restrict f a.unop)

variable {E C : TopCat.{0}} {p : E ⟶ X} (P : FiniteCover p)
  (q : E ⟶ C) (g : C ⟶ S) (h : q ≫ g = p ≫ f) (γ : cochainCocycles (K E) 4)

private theorem cocycleClosed : (K E).d 4 5 γ.val = 0 :=
  (mem_cochainCocycles_iff _ _ _).mp γ.property

/-- In coefficient degree zero, the degree-four shifted presheaf action
is exactly the original cup-and-trace map on ordinary cohomology. -/
theorem presheafShiftedAction_degreeFour :
    homologyMap (presheafShiftedAction P f q g h γ.val (cocycleClosed γ)) 4 ≫
      (targetBettiPresheafIso f).hom =
    (sourceBettiPresheafIso g).hom ≫ surfaceBettiPresheafAction P f q g h γ 0 := by
  let M := presheafShiftedAction P f q g h γ.val (cocycleClosed γ)
  apply NatTrans.ext
  funext U
  let V := U.unop
  let N := openActionShifted P f q g h γ.val (cocycleClosed γ) V
  let F := (EvZ V).map M
  let ψ := (evalIso ((L g)⟦k⟧) V)
  let η := (evalIso (L f) V)
  let x := H.map (evShift g V).hom
  let y := H.map (evExt f V).hom
  let σ := shiftHomIso g V
  let g₀ := extHomIso g V 0
  let f₄ := extHomIso f V 4
  have hf : H.map F ≫ y = x ≫ H.map N := by
    have hf' : F ≫ (evExt f V).hom = (evShift g V).hom ≫ N :=
      (eval_presheafShiftedAction P f q g h γ.val (cocycleClosed γ) V).trans (Category.assoc _ _ _).symm
    simpa only [Functor.map_comp] using congrArg H.map hf'
  have hn := evalIso_hom_naturality M V
  change (homologyMap M 4).app U ≫ η.inv ≫ y ≫ f₄.hom =
    ψ.inv ≫ x ≫ σ.hom ≫ g₀.hom ≫ surfaceBettiOpenAction P f q g h γ V 0
  rw [← cancel_epi ψ.hom, ← reassoc_of% hn, η.hom_inv_id_assoc, ψ.hom_inv_id_assoc,
    reassoc_of% hf]
  have hO : surfaceBettiOpenAction P f q g h γ V 0 =
      g₀.inv ≫ σ.inv ≫ H.map N ≫ f₄.hom := rfl
  rw [hO, g₀.hom_inv_id_assoc, σ.hom_inv_id_assoc]

#print axioms targetBettiPresheafIso
#print axioms sourceBettiPresheafIso
#print axioms presheafShiftedAction_degreeFour

end
end MumfordUpstream.CurveSurfacePresheafNormalization
