import MumfordUpstream.SupportedRestriction
import MumfordUpstream.LocalSupportInjective
import MumfordUpstream.DerivedRestrictionAdjunction
import OAI.AlgebraicTopology.Support.FlasqueSections

/-! # Derived direct image of the supported complex on an open subspace -/

namespace MumfordUpstream.SupportedDerivedRestriction

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open OAI.AlgebraicTopology.Sheaf
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.NestedLocalization.TopCat.Sheaf
open MumfordUpstream.LocalSupportInjective MumfordUpstream.SupportedRestriction
open MumfordUpstream.DerivedRestrictionAdjunction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev Ab := AddCommGrpCat.{0}
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab
private abbrev openTop {X : TopCat.{0}} (U : Opens X) := (Opens.toTopCat X).obj U

local instance ambientHasDerived (X : TopCat.{0}) : HasDerivedCategory (ASh X) :=
  HasDerivedCategory.standard _

local instance openPushforward_additive {X : TopCat.{0}} (U : Opens X) :
    (TopCat.Sheaf.pushforward Ab U.inclusion').Additive where
  map_add := by intros; rfl

local instance openRestrictionPushforward_additive {X : TopCat.{0}} (U : Opens X) :
    (openRestrictionPushforward X U).Additive where
  map_add := by intros; rfl

private abbrev openPushforward {X : TopCat.{0}} (U : Opens X) := TopCat.Sheaf.pushforward Ab U.inclusion'
private abbrev openPullback {X : TopCat.{0}} (U : Opens X) := U.isOpenEmbedding.sheafPullback Ab

local instance openPullback_additive {X : TopCat.{0}} (U : Opens X) : (openPullback U).Additive :=
  OpenRestriction.TopCat.openSheafRestriction_additive X U

/-- The right derived unit for open pushforward is invertible on a bounded-below
complex of flasque sheaves. -/
theorem openPushforwardUnit_isIso_of_flasque {X : TopCat.{0}} (U : Opens X)
    (K : CochainComplex.Plus (ASh (openTop U))) (a : ℤ) [K.obj.IsStrictlyGE a]
    (hK : ∀ n, (K.obj.X n).IsFlasque) : IsIso ((openPushforward U).rightDerivedFunctorPlusUnit.app K) := by
  let F := openPushforward U
  obtain ⟨L, hL, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective K a
  let : L.obj.IsStrictlyGE a := hL
  let ι := (InjectiveObject.ι (ASh (openTop U))).mapCochainComplexPlus
  let K' := ι.obj L
  let : K'.obj.IsStrictlyGE a := by
    change CochainComplex.IsStrictlyGE
      (((InjectiveObject.ι (ASh (openTop U))).mapHomologicalComplex (.up ℤ)).obj L.obj) a
    infer_instance
  let : QuasiIso i.hom := hi
  have hL' (n : ℤ) : (K'.obj.X n).IsFlasque := by
    let : Injective (K'.obj.X n) := (L.obj.X n).property
    exact InjectiveFlasque.TopCat.injective_isFlasque _ _
  have hmap : QuasiIso (F.mapCochainComplexPlus.map i).hom :=
    openPushforward_quasiIso_of_flasque U i.hom a a hK hL'
  let p := DerivedCategory.Plus.Q (C := ASh (openTop U))
  let q := DerivedCategory.Plus.Q (C := ASh X)
  let : IsIso (p.map i) := Localization.inverts p (CochainComplex.Plus.quasiIso _) i hi
  let : IsIso (q.map (F.mapCochainComplexPlus.map i)) := Localization.inverts q
    (CochainComplex.Plus.quasiIso _) (F.mapCochainComplexPlus.map i) hmap
  let : IsIso (F.rightDerivedFunctorPlusUnit.app K') := inferInstance
  have e := F.rightDerivedFunctorPlusUnit.naturality i
  change q.map (F.mapCochainComplexPlus.map i) ≫ F.rightDerivedFunctorPlusUnit.app K' =
    F.rightDerivedFunctorPlusUnit.app K ≫ F.rightDerivedFunctorPlus.map (p.map i) at e
  have : IsIso (F.rightDerivedFunctorPlusUnit.app K ≫ F.rightDerivedFunctorPlus.map (p.map i)) := by
    rw [← e]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (F.rightDerivedFunctorPlus.map (p.map i))

private abbrev betweenComplex (X : TopCat.{0}) {U V : Opens X} (h : V ≤ U)
    (K : CochainComplex.Plus (ASh X)) := (sheafSectionsBetweenOpens X h).mapCochainComplexPlus.obj K

private abbrev supportInOpen (X : TopCat.{0}) (U V : Opens X) (K : CochainComplex.Plus (ASh X)) :=
  ((sheafSectionsSupportedOutside X V ⋙ openPullback U).mapCochainComplexPlus).obj K

/-- The last complex of the actual nested-support sequence computes the derived pushforward
of the ambient supported complex restricted to the larger open. -/
def supportedRestrictionDerivedIso (X : TopCat.{0}) {U V : Opens X} (h : V ≤ U)
    (K : CochainComplex.Plus (ASh X)) (a : ℤ) [K.obj.IsStrictlyGE a]
    (hK : ∀ n, (K.obj.X n).IsFlasque) :
    DerivedCategory.Plus.Q.obj (betweenComplex X h K) ≅
      (openPushforward U).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj (supportInOpen X U V K)) := by
  let J := supportInOpen X U V K
  let : J.obj.IsStrictlyGE a := by
    change CochainComplex.IsStrictlyGE
      (((sheafSectionsSupportedOutside X V ⋙ openPullback U).mapHomologicalComplex (.up ℤ)).obj K.obj) a
    infer_instance
  have hJ (n : ℤ) : (J.obj.X n).IsFlasque := by
    change ((openPullback U).obj ((sheafSectionsSupportedOutside X V).obj (K.obj.X n))).IsFlasque
    let := hK n
    exact OpenRestriction.TopCat.openSheafRestriction_isFlasque X U _
  let hU := openPushforwardUnit_isIso_of_flasque U J a hJ
  let E := NatIso.mapHomologicalComplex (supportRestrictionToNestedNatIso X h) (.up ℤ)
  let e : (openPushforward U).mapCochainComplexPlus.obj J ≅ betweenComplex X h K :=
    (CochainComplex.Plus.ι (ASh X)).preimageIso (E.app K.obj)
  exact DerivedCategory.Plus.Q.mapIso e.symm ≪≫
    (@asIso _ _ _ _ ((openPushforward U).rightDerivedFunctorPlusUnit.app J) hU)

set_option maxHeartbeats 1000000 in
/-- The nested-support arrow followed by the derived direct-image comparison
is the derived adjunction unit of genuine restriction to the larger open,
normalized by the comparison for the exact restriction functor. -/
theorem supportedRestrictionDerivedIso_unit (X : TopCat.{0}) {U V : Opens X} (h : V ≤ U)
    (K : CochainComplex.Plus (ASh X)) (a : ℤ) [K.obj.IsStrictlyGE a]
    (hK : ∀ n, (K.obj.X n).IsFlasque) :
    let L := (sheafSectionsSupportedOutside X V).mapCochainComplexPlus.obj K
    let F := openPushforward U
    let G := openPullback U
    let Q := (DerivedCategory.Plus.Q (C := ASh X))
    let adj := OpenRestriction.TopCat.openSheafRestrictionAdjunction X U
    let u := G.rightDerivedFunctorPlusUnit.app L
    letI : IsIso u := Mumford.DeligneIntersectionComplex.isIso_rightDerivedUnit_of_exact G L
    let f : L ⟶ betweenComplex X h K :=
      ⟨(nestedSupportRestrictionComplexShortComplex X h K.obj).g⟩
    Q.map f ≫ (supportedRestrictionDerivedIso X h K a hK).hom =
      (exactLeftDerivedAdjunction G F adj).unit.app (Q.obj L) ≫ F.rightDerivedFunctorPlus.map (inv u) := by
  dsimp only
  rw [exactLeftDerivedAdjunction_unit]
  let L := (sheafSectionsSupportedOutside X V).mapCochainComplexPlus.obj K
  let F := openPushforward U
  let G := openPullback U
  let Q := DerivedCategory.Plus.Q (C := ASh X)
  let adj := OpenRestriction.TopCat.openSheafRestrictionAdjunction X U
  let f : L ⟶ betweenComplex X h K := ⟨(nestedSupportRestrictionComplexShortComplex X h K.obj).g⟩
  let E := NatIso.mapHomologicalComplex (supportRestrictionToNestedNatIso X h) (.up ℤ)
  let e : F.mapCochainComplexPlus.obj (G.mapCochainComplexPlus.obj L) ≅ betweenComplex X h K :=
    (CochainComplex.Plus.ι (ASh X)).preimageIso (E.app K.obj)
  let η : L ⟶ F.mapCochainComplexPlus.obj (G.mapCochainComplexPlus.obj L) :=
    ⟨{ f n := adj.unit.app (L.obj.X n)
       comm' := fun i j _ => (adj.unit.naturality (L.obj.d i j)).symm }⟩
  let u := F.rightDerivedFunctorPlusUnit.app (G.mapCochainComplexPlus.obj L)
  change Q.map f ≫ Q.map e.inv ≫ u = Q.map η ≫ u
  have he : f ≫ e.inv = η := by
    apply (cancel_mono e.hom).1
    rw [Category.assoc, e.inv_hom_id, Category.comp_id]
    apply (CochainComplex.Plus.ι (ASh X)).map_injective
    apply HomologicalComplex.Hom.ext
    funext n
    change f.hom.f n = η.hom.f n ≫ e.hom.hom.f n
    let b : (CochainComplex.Plus.ι (ASh X)).obj (F.mapCochainComplexPlus.obj (G.mapCochainComplexPlus.obj L)) ⟶
        (CochainComplex.Plus.ι (ASh X)).obj (betweenComplex X h K) := (E.app K.obj).hom
    have hE : e.hom.hom = (E.app K.obj).hom :=
      (CochainComplex.Plus.ι (ASh X)).map_preimage b
    rw [hE]
    change (toSheafSectionsBetweenOpens X h).app (K.obj.X n) = _
    change _ = adj.unit.app (L.obj.X n) ≫ (E.hom.app K.obj).f n
    change _ = ((toOpenRestrictionPushforward X U).app ((sheafSectionsSupportedOutside X V).obj (K.obj.X n))) ≫ _
    change _ = _ ≫ (supportRestrictionToNestedIso X h (K.obj.X n)).hom
    exact (supportRestrictionToNestedIso_square X h (K.obj.X n)).symm
  rw [← Q.map_comp_assoc, he]

#print axioms openPushforwardUnit_isIso_of_flasque
#print axioms supportedRestrictionDerivedIso
#print axioms supportedRestrictionDerivedIso_unit

end

end MumfordUpstream.SupportedDerivedRestriction
