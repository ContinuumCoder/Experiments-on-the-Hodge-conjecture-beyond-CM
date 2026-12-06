import MumfordUpstream.TopologicalCochainPushforward

/-! Composition of continuous direct images adds no transport to an
underlying additive section, in either association of three maps. -/

namespace MumfordUpstream.TopologicalCochainPushforward

open CategoryTheory TopologicalSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward AddCommGrpCat.{0} f

theorem additivePushforwardComposition_hom_assoc {X Y Z W : TopCat.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) (M : X.Sheaf AddCommGrpCat.{0}) :
    (P h).map ((additivePushforwardComposition f g).hom.app M) ≫
      (additivePushforwardComposition (f ≫ g) h).hom.app M =
    (additivePushforwardComposition g h).hom.app ((P f).obj M) ≫
      (additivePushforwardComposition f (g ≫ h)).hom.app M := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext O
  apply ConcreteCategory.hom_ext
  intro x
  rfl

theorem additivePushforwardComposition_readout_under_outer {X Y Z W : TopCat.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
    {K : X.Sheaf AddCommGrpCat.{0}} {L : Y.Sheaf AddCommGrpCat.{0}} {M : Z.Sheaf AddCommGrpCat.{0}}
    (m : M ⟶ (P g).obj L) (n : L ⟶ (P f).obj K) :
    (P h).map m ≫ (additivePushforwardComposition g h).hom.app L ≫
      (P (g ≫ h)).map n ≫ (additivePushforwardComposition f (g ≫ h)).hom.app K =
    (P h).map (m ≫ (P g).map n ≫ (additivePushforwardComposition f g).hom.app K) ≫
      (additivePushforwardComposition (f ≫ g) h).hom.app K := by
  let e := additivePushforwardComposition g h
  have he : (P h).map ((P g).map n) ≫ e.hom.app ((P f).obj K) =
      e.hom.app L ≫ (P (g ≫ h)).map n := e.hom.naturality n
  simp only [Functor.map_comp,Category.assoc]
  rw [← Category.assoc (e.hom.app L), ← he]
  simp only [Category.assoc]
  rw [← additivePushforwardComposition_hom_assoc f g h K]

theorem additivePushforwardComposition_readout_reindex {X Y Z W : TopCat.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) {p : Y ⟶ W} {q : X ⟶ W}
    (h₁ : g ≫ h = p) (h₂ : f ≫ p = q)
    {K : X.Sheaf AddCommGrpCat.{0}} {L : Y.Sheaf AddCommGrpCat.{0}} {M : Z.Sheaf AddCommGrpCat.{0}}
    (m : M ⟶ (P g).obj L) (n : L ⟶ (P f).obj K) :
    (P h).map m ≫ (additivePushforwardComposition g h ≪≫ eqToIso (congrArg (fun z => P z) h₁)).hom.app L ≫
      (P p).map n ≫ (additivePushforwardComposition f p ≪≫ eqToIso (congrArg (fun z => P z) h₂)).hom.app K =
    (P h).map (m ≫ (P g).map n ≫ (additivePushforwardComposition f g).hom.app K) ≫
      (additivePushforwardComposition (f ≫ g) h ≪≫ eqToIso (congrArg (fun z => P z)
        ((Category.assoc f g h).trans ((congrArg (f ≫ ·) h₁).trans h₂)))).hom.app K := by
  subst p
  subst q
  change (P h).map m ≫ (additivePushforwardComposition g h).hom.app L ≫ 𝟙 _ ≫
    (P (g ≫ h)).map n ≫ (additivePushforwardComposition f (g ≫ h)).hom.app K ≫ 𝟙 _ =
    (P h).map (m ≫ (P g).map n ≫ (additivePushforwardComposition f g).hom.app K) ≫
      (additivePushforwardComposition (f ≫ g) h).hom.app K ≫ 𝟙 _
  simp only [Category.id_comp,Category.comp_id]
  exact additivePushforwardComposition_readout_under_outer f g h m n

theorem additivePushforwardComposition_transport_outer {X Y Z : TopCat.{0}}
    {f f' : X ⟶ Y} (e : f = f') (g : Y ⟶ Z) {h : X ⟶ Z} (he : f' ≫ g = h)
    (K : X.Sheaf AddCommGrpCat.{0}) :
    (P g).map ((eqToIso (congrArg (fun a => P a) e)).hom.app K) ≫
      (additivePushforwardComposition f' g ≪≫ eqToIso (congrArg (fun a => P a) he)).hom.app K =
      (additivePushforwardComposition f g ≪≫
        eqToIso (congrArg (fun a => P a) ((congrArg (· ≫ g) e).trans he))).hom.app K := by
  subst f'
  change (P g).map (𝟙 ((P f).obj K)) ≫ _ = _
  rw [(P g).map_id,Category.id_comp]
  try rfl

theorem additivePushforwardComposition_transport_result {X Y Z : TopCat.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) {h h' : X ⟶ Z} (e : f ≫ g = h) (e' : h = h')
    (K : X.Sheaf AddCommGrpCat.{0}) :
    (additivePushforwardComposition f g ≪≫ eqToIso (congrArg (fun a => P a) e)).hom.app K ≫
      (eqToIso (congrArg (fun a => P a) e')).hom.app K =
    (additivePushforwardComposition f g ≪≫ eqToIso (congrArg (fun a => P a) (e.trans e'))).hom.app K := by
  subst h
  subst h'
  change (_ ≫ 𝟙 _) ≫ 𝟙 _ = _ ≫ 𝟙 _
  simp only [Category.comp_id]

#print axioms additivePushforwardComposition_hom_assoc
#print axioms additivePushforwardComposition_readout_under_outer
#print axioms additivePushforwardComposition_readout_reindex
#print axioms additivePushforwardComposition_transport_outer
#print axioms additivePushforwardComposition_transport_result

end
end MumfordUpstream.TopologicalCochainPushforward
