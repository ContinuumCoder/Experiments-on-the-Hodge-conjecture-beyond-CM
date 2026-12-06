import MumfordUpstream.AdditivePushforwardCompositionCoherence

/-! A form read on a closed subset has the same direct image along the
two paths in a commuting square of spaces. -/

namespace MumfordUpstream.TopologicalCochainPushforward

open CategoryTheory TopologicalSpace

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private abbrev B := AddCommGrpCat.{0}
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward B f
private abbrev c {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) := additivePushforwardComposition f g
private abbrev reindex {X Y : TopCat.{0}} {f g : X ⟶ Y} (e : f = g) :=
  eqToIso (congrArg (fun f => P f) e)

private theorem composeTransport {A B C : TopCat.{0}} (d : A ⟶ B) {f g : B ⟶ C} (h : f = g)
    {s : A ⟶ C} (hs : d ≫ g = s) {N : B.Sheaf AddCommGrpCat.{0}} {K : A.Sheaf AddCommGrpCat.{0}}
    (v : N ⟶ (P d).obj K) :
    (reindex h).hom.app N ≫ (P g).map v ≫ (c d g ≪≫ reindex hs).hom.app K =
    (P f).map v ≫ (c d f ≪≫ reindex ((congrArg (d ≫ ·) h).trans hs)).hom.app K := by
  subst g
  change 𝟙 _ ≫ _ = _
  rw [Category.id_comp]

private theorem combineOrdinaryPushforward {A B C D : TopCat.{0}}
    (d : A ⟶ B) (u : B ⟶ C) (i : C ⟶ D) {K : A.Sheaf AddCommGrpCat.{0}}
    {N : B.Sheaf AddCommGrpCat.{0}} (v : N ⟶ (P d).obj K) :
    (P i).map ((P u).map v ≫ (c d u).hom.app K) ≫ (c (d ≫ u) i).hom.app K =
    (c u i).hom.app N ≫ (P (u ≫ i)).map v ≫ (c d (u ≫ i)).hom.app K := by
  have h := (c u i).hom.naturality v
  change (P i).map ((P u).map v) ≫ (c u i).hom.app ((P d).obj K) =
    (c u i).hom.app N ≫ (P (u ≫ i)).map v at h
  let x := (P i).map ((P u).map v)
  let y := (P i).map ((c d u).hom.app K)
  let z := (c (d ≫ u) i).hom.app K
  let v₁ := (c u i).hom.app ((P d).obj K)
  let v₂ := (c d (u ≫ i)).hom.app K
  have hcomp : y ≫ z = v₁ ≫ v₂ := additivePushforwardComposition_hom_assoc d u i K
  exact (congrArg (· ≫ z) ((P i).map_comp ((P u).map v) ((c d u).hom.app K))).trans
    ((Category.assoc x y z).trans ((congrArg (x ≫ ·) hcomp).trans
      ((Category.assoc x v₁ v₂).symm.trans
        ((congrArg (· ≫ v₂) h).trans (Category.assoc _ _ _)))))

theorem closedPushforwardSquare_ordinaryReadout
    {A D C X Y : TopCat.{0}} (d : A ⟶ D) (u : D ⟶ C) (i : C ⟶ Y)
    (j : D ⟶ X) (f : X ⟶ Y) (h : u ≫ i = j ≫ f)
    {K : A.Sheaf B} {N : D.Sheaf B} (v : N ⟶ (P d).obj K)
    (hp : (d ≫ j) ≫ f = (d ≫ u) ≫ i) :
    (c u i ≪≫ reindex h ≪≫ (c j f).symm).hom.app N ≫
      (P f).map ((P j).map v ≫ (c d j).hom.app K) ≫
      (c (d ≫ j) f ≪≫ reindex hp).hom.app K =
    (P i).map ((P u).map v ≫ (c d u).hom.app K) ≫ (c (d ≫ u) i).hom.app K := by
  let B₁ := c u i
  let B₂ := c j f
  let h' : d ≫ (j ≫ f) = (d ≫ u) ≫ i := (Category.assoc d j f).symm.trans hp
  let h'' : d ≫ (u ≫ i) = (d ≫ u) ≫ i := (Category.assoc d u i).symm
  let w := (reindex hp).hom.app K
  have h₂ : (P f).map ((P j).map v ≫ (c d j).hom.app K) ≫ (c (d ≫ j) f).hom.app K =
      B₂.hom.app N ≫ (P (j ≫ f)).map v ≫ (c d (j ≫ f)).hom.app K :=
    combineOrdinaryPushforward d j f v
  have h₁ : (P i).map ((P u).map v ≫ (c d u).hom.app K) ≫ (c (d ≫ u) i).hom.app K =
      B₁.hom.app N ≫ (P (u ≫ i)).map v ≫ (c d (u ≫ i)).hom.app K :=
    combineOrdinaryPushforward d u i v
  have ht := composeTransport d h h' v
  have hTop :
      (c d (j ≫ f)).hom.app K ≫ w = (c d (j ≫ f) ≪≫ reindex h').hom.app K := by
    rfl
  change (B₁.hom.app N ≫ (reindex h).hom.app N ≫ B₂.inv.app N) ≫
      (P f).map ((P j).map v ≫ (c d j).hom.app K) ≫
        (c (d ≫ j) f).hom.app K ≫ w = _
  rw [← Category.assoc ((P f).map _),h₂,h₁]
  simp only [Category.assoc,Iso.inv_hom_id_app_assoc]
  rw [hTop,ht]
  rfl

#print axioms closedPushforwardSquare_ordinaryReadout

end
end MumfordUpstream.TopologicalCochainPushforward

