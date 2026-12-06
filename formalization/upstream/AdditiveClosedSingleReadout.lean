import MumfordUpstream.ClosedZariskiHypercohomology
import MumfordUpstream.RelativeBettiDerivedOpenRestriction
import MumfordUpstream.DerivedPushforwardCoefficient
import MumfordUpstream.DerivedCompositeShift
import MumfordUpstream.AdditiveOpenGlobalRectangle
import MumfordUpstream.ClosedGlobalTopNaturality
import MumfordUpstream.AdditiveSingleShiftTransport
import MumfordUpstream.ClosedPushforwardCochainReadout

/-! Canonical global readout of a shifted closed coefficient line, natural
in maps of underlying additive sheaves. -/

namespace MumfordUpstream.AdditiveClosedSingleReadout

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open CategoryTheory.Functor
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.ClosedZariskiHypercohomology MumfordUpstream.ZariskiLowDegreeLeray
open MumfordUpstream.DerivedCompositeShift
open MumfordUpstream.AdditiveOpenGlobalRectangle
open MumfordUpstream.ClosedGlobalTopNaturality MumfordUpstream.AdditiveSingleShiftTransport
open MumfordUpstream.DerivedNatIsoShift
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev Γ₀ (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) Ab
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X

local instance additiveClosedSingleGrpDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance additiveClosedSingleSheafDerived (X : TopCat.{0}) : HasDerivedCategory (A X) :=
  HasDerivedCategory.standard _
local instance additiveClosedSingleΓ₀Add (X : TopCat.{0}) : (Γ₀ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Ab).right_adjoint_additive
local instance additiveClosedSingleΓAdd (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩
local instance additiveClosedSingleΓ₀Shift (X : TopCat.{0}) : (Γ₀ X).rightDerivedFunctorPlus.CommShift ℤ :=
  standardRightDerivedCommShift (Γ₀ X)
local instance additiveClosedSinglePushAdd {D X : TopCat.{0}} (f : D ⟶ X) :
    (TopCat.Sheaf.pushforward Ab f).Additive := ⟨by intros; rfl⟩

private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor Ab n
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev P {D X : TopCat.{0}} (f : D ⟶ X) := TopCat.Sheaf.pushforward Ab f
private abbrev S (X : TopCat.{0}) (n : ℤ) := DerivedCategory.Plus.singleFunctor (A X) n
private abbrev Γd (X : TopCat.{0}) := (Γ X).rightDerivedFunctorPlus
private abbrev Γ₀d (X : TopCat.{0}) := (Γ₀ X).rightDerivedFunctorPlus

private def boundedSingle (X : TopCat.{0}) (n : ℤ) : A X ⥤ CochainComplex.Plus (A X) where
  obj L := ⟨(CochainComplex.singleFunctor (A X) n).obj L,⟨n,inferInstance⟩⟩
  map m := ⟨(CochainComplex.singleFunctor (A X) n).map m⟩
  map_id L := by apply (CochainComplex.Plus.ι (A X)).map_injective; exact (CochainComplex.singleFunctor (A X) n).map_id L
  map_comp m g := by apply (CochainComplex.Plus.ι (A X)).map_injective; exact (CochainComplex.singleFunctor (A X) n).map_comp m g

private def pushSingle {D X : TopCat.{0}} (f : D ⟶ X) (n : ℤ) :
    boundedSingle D n ⋙ (P f).mapCochainComplexPlus ≅ P f ⋙ boundedSingle X n := by
  let t := singleMapHomologicalComplex (P f) (.up ℤ) n
  let F := CochainComplex.Plus.fullyFaithfulι (A X)
  let e (L : A D) : (boundedSingle D n ⋙ (P f).mapCochainComplexPlus).obj L ≅
      (P f ⋙ boundedSingle X n).obj L := F.preimageIso (t.app L)
  refine NatIso.ofComponents e (fun {L M} m => ?_)
  apply (CochainComplex.Plus.ι (A X)).map_injective
  rw [Functor.map_comp,Functor.map_comp]
  change _ ≫ (CochainComplex.Plus.ι (A X)).map ((e M).hom) =
    (CochainComplex.Plus.ι (A X)).map ((e L).hom) ≫ _
  rw [show (CochainComplex.Plus.ι (A X)).map (e M).hom = t.hom.app M from F.map_preimage _,
    show (CochainComplex.Plus.ι (A X)).map (e L).hom = t.hom.app L from F.map_preimage _]
  exact t.hom.naturality m

/-- The canonical bounded-below direct image of a single sheaf on a
closed subspace. -/
def additiveClosedSingleTransport {D X : TopCat.{0}} (f : D ⟶ X)
    (hf : Topology.IsClosedEmbedding f) (n : ℤ) :
    S D n ⋙ (P f).rightDerivedFunctorPlus ≅ P f ⋙ S X n := by
  let p := P f
  let q := boundedSingle D n
  let u : q ⋙ p.mapCochainComplexPlus ⋙ Q X ≅ q ⋙ Q D ⋙ p.rightDerivedFunctorPlus := by
    apply NatIso.ofComponents (fun L => ?_) (fun m => ?_)
    · exact @asIso _ _ _ _ (p.rightDerivedFunctorPlusUnit.app (q.obj L))
        (closedPushforward_derivedUnit_isIso f hf (q.obj L))
    · exact p.rightDerivedFunctorPlusUnit.naturality (q.map m)
  exact (Functor.associator q (Q D) p.rightDerivedFunctorPlus) ≪≫ u.symm ≪≫
      (Functor.associator q p.mapCochainComplexPlus (Q X)).symm ≪≫
      isoWhiskerRight (pushSingle f n) (Q X) ≪≫
      Functor.associator p (boundedSingle X n) (Q X)

/-- Read a singly shifted additive sheaf on a closed subspace through
ordinary derived sections on that subspace. -/
def additiveClosedSingleDerivedTopIso {D X : TopCat.{0}} (f : D ⟶ X)
    (hf : Topology.IsClosedEmbedding f) (n : ℤ) :
    P f ⋙ S X n ⋙ Γd X ≅ S D n ⋙ Γd D :=
  (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (additiveClosedSingleTransport f hf n).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    isoWhiskerLeft _ (additiveDerivedSections_pushforwardIso f)

/-- The natural comparison for derived global sections of actual closed
pushforward applied to a single sheaf in a fixed degree. -/
def additiveClosedSingleDerivedIso {D X : TopCat.{0}} (f : D ⟶ X)
    (hf : Topology.IsClosedEmbedding f) (n : ℤ) :
    P f ⋙ S X n ⋙ Γd X ≅ S D n ⋙ Γ₀d D :=
  isoWhiskerLeft _ (isoWhiskerLeft _ (derivedGlobalTopIso X).symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    isoWhiskerRight (additiveClosedSingleTransport f hf n).symm _ ≪≫
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ (derivedGlobalSectionsDirectImageIso f)

theorem additiveClosedSingleDerivedIso_hom_app {D X : TopCat.{0}} (f : D ⟶ X)
    (hf : Topology.IsClosedEmbedding f) (n : ℤ) (L : A D) :
    (additiveClosedSingleDerivedIso f hf n).hom.app L =
      (derivedGlobalTopIso X).inv.app ((S X n).obj ((P f).obj L)) ≫
        (Γ₀d X).map ((Q X).map ((pushSingle f n).inv.app L)) ≫
        (closedPushforwardHypercohomologyIso f hf ((boundedSingle D n).obj L)).hom := by
  rw [closedPushforwardHypercohomologyIso_hom]
  simp only [additiveClosedSingleDerivedIso,additiveClosedSingleTransport,Iso.trans_hom,Iso.trans_inv,
    Iso.symm_hom,Iso.symm_inv,NatTrans.comp_app,Functor.isoWhiskerLeft_hom,Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_inv,Functor.isoWhiskerRight_inv,Functor.whiskerLeft_app,
    Functor.whiskerRight_app,Functor.associator_hom_app,Functor.associator_inv_app,
    Functor.map_comp,Category.assoc,Category.id_comp,Category.comp_id]
  let K := (S D n).obj L
  let s := ((pushSingle f n).inv.app L)
  let v := ((P f).rightDerivedFunctorPlusUnit.app ((boundedSingle D n).obj L))
  let t := (derivedGlobalSectionsDirectImageIso f).hom.app K
  let e := (derivedGlobalTopIso X).inv.app ((S X n).obj ((P f).obj L))
  change e ≫ (Γ₀d X).map (𝟙 _) ≫ (Γ₀d X).map ((Q X).map s) ≫ (Γ₀d X).map v ≫ t =
    e ≫ (Γ₀d X).map ((Q X).map s) ≫ (Γ₀d X).map v ≫ t
  rw [(Γ₀d X).map_id,Category.id_comp]

/-- Remove the normal degree on the closed coefficient line after
derived global sections. -/
def additiveClosedSingleReadout {D X : TopCat.{0}} (f : D ⟶ X)
    (hf : Topology.IsClosedEmbedding f) (a n : ℤ) :
    P f ⋙ S X a ⋙ Γd X ⋙ H (a + n) ≅ S D 0 ⋙ Γ₀d D ⋙ H n := by
  let e := additiveClosedSingleDerivedIso f hf a
  let r := (DerivedCategory.Plus.singleFunctors (A D)).shiftIso (-a) a 0 (by omega)
  let s := (Γ₀d D).commShiftIso (-a)
  let t := (H 0).shiftIso (-a) (a + n) n (by omega)
  let F := S D 0
  let U := shiftFunctor (DerivedCategory.Plus (A D)) (-a)
  let V := shiftFunctor (DerivedCategory.Plus Ab) (-a)
  let J := H (a+n)
  let y : (S D a ⋙ Γ₀d D) ⋙ J ≅ F ⋙ Γ₀d D ⋙ H n :=
    isoWhiskerRight (isoWhiskerRight r.symm _ ≪≫ (Functor.associator F U _) ≪≫
      isoWhiskerLeft F s) J ≪≫
    Functor.associator F (Γ₀d D ⋙ V) J ≪≫
    isoWhiskerLeft F (Functor.associator (Γ₀d D) V J ≪≫ isoWhiskerLeft (Γ₀d D) t)
  exact NatIso.ofComponents (fun L => J.mapIso (e.app L) ≪≫ y.app L) (fun m => by
      change J.map ((P f ⋙ S X a ⋙ Γd X).map m) ≫ J.map (e.hom.app _) ≫ y.hom.app _ =
        (J.map (e.hom.app _) ≫ y.hom.app _) ≫ _
      have hm := y.hom.naturality m
      change J.map ((S D a ⋙ Γ₀d D).map m) ≫ y.hom.app _ =
        y.hom.app _ ≫ (S D 0 ⋙ Γ₀d D ⋙ H n).map m at hm
      rw [← J.map_comp_assoc,e.hom.naturality,J.map_comp_assoc,hm,Category.assoc])

theorem additiveClosedSingleReadout_hom_app {D X : TopCat.{0}} (f : D ⟶ X)
    (hf : Topology.IsClosedEmbedding f) (a n : ℤ) (L : A D) :
    (additiveClosedSingleReadout f hf a n).hom.app L =
      (H (a+n)).map ((additiveClosedSingleDerivedIso f hf a).hom.app L) ≫
        (H (a+n)).map ((Γ₀d D).map
          (((DerivedCategory.Plus.singleFunctors (A D)).shiftIso (-a) a 0 (by omega)).inv.app L)) ≫
        (H (a+n)).map (((Γ₀d D).commShiftIso (-a)).hom.app ((S D 0).obj L)) ≫
        ((H 0).shiftIso (-a) (a+n) n (by omega)).hom.app ((Γ₀d D).obj ((S D 0).obj L)) := by
  simp only [additiveClosedSingleReadout,NatIso.ofComponents_hom_app,Iso.app_hom,Iso.trans_hom,Functor.mapIso_hom,
    Iso.symm_hom,NatTrans.comp_app,Functor.isoWhiskerLeft_hom,Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app,Functor.whiskerRight_app,Functor.associator_hom_app,Functor.map_comp,
    Category.assoc,Category.id_comp,Category.comp_id]

#print axioms additiveClosedSingleReadout

private theorem additiveClosedSingleDerivedIso_top {D X : TopCat.{0}} (f : D ⟶ X)
    (hf : Topology.IsClosedEmbedding f) (n : ℤ) (L : A D) :
    (additiveClosedSingleDerivedIso f hf n).hom.app L ≫
      (derivedGlobalTopIso D).hom.app ((S D n).obj L) =
    (additiveClosedSingleDerivedTopIso f hf n).hom.app L := by
  let K := (S D n).obj L
  let u := (additiveClosedSingleTransport f hf n).app L
  let g := (derivedGlobalTopIso X).inv
  let a := (derivedGlobalSectionsDirectImageIso f).hom.app K
  let b := (additiveDerivedSections_pushforwardIso f).hom.app K
  let v := (derivedGlobalTopIso D).hom.app K
  have h₁ : (additiveClosedSingleDerivedIso f hf n).hom.app L =
      g.app ((S X n).obj ((P f).obj L)) ≫ (Γ₀d X).map u.inv ≫ a := by
    simp only [additiveClosedSingleDerivedIso,Iso.trans_hom,Iso.symm_hom,NatTrans.comp_app,
      Functor.isoWhiskerLeft_hom,Functor.isoWhiskerRight_hom,Functor.whiskerLeft_app,Functor.whiskerRight_app,
      Functor.associator_hom_app,Functor.associator_inv_app,
      Category.id_comp,Category.comp_id,Category.assoc]
    rfl
  have h₂ : (additiveClosedSingleDerivedTopIso f hf n).hom.app L = (Γd X).map u.inv ≫ b := by
    unfold additiveClosedSingleDerivedTopIso
    simp only [Iso.trans_hom,Iso.symm_hom,NatTrans.comp_app,Functor.isoWhiskerLeft_hom,Functor.isoWhiskerRight_hom,
      Functor.whiskerLeft_app,Functor.whiskerRight_app,Functor.associator_hom_app,Functor.associator_inv_app,
      Category.id_comp,Category.comp_id]
    rfl
  have h := derivedGlobalSectionsDirectImage_top f K
  change (derivedGlobalTopIso X).hom.app _ ≫ b = a ≫ v at h
  have hn : g.app ((S X n).obj ((P f).obj L)) ≫ (Γ₀d X).map u.inv =
      (Γd X).map u.inv ≫ g.app _ := (g.naturality u.inv).symm
  let z := (derivedGlobalTopIso X).app ((P f).rightDerivedFunctorPlus.obj K)
  have hz : z.inv ≫ a ≫ v = b := (congrArg (z.inv ≫ ·) h.symm).trans (z.inv_hom_id_assoc b)
  rw [h₁,h₂]
  simp only [Category.assoc,reassoc_of% hn]
  exact congrArg ((Γd X).map u.inv ≫ ·) hz

local instance (priority := 2000) additiveClosedReadoutDerivedShift {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
    (F : C ⥤ D) [F.Additive] : F.rightDerivedFunctorPlus.CommShift ℤ :=
  Functor.instCommShiftPlusRightDerivedFunctorPlusInt F

/-- Removing the normal degree in the terminal-open realization gives
the same ordinary cohomology class. -/
theorem additiveClosedSingleReadout_top {D X : TopCat.{0}} (f : D ⟶ X)
    (hf : Topology.IsClosedEmbedding f) (a n : ℤ) (L : A D) :
    (additiveClosedSingleReadout f hf a n).hom.app L ≫
      (H n).map ((derivedGlobalTopIso D).hom.app ((S D 0).obj L)) =
    (H (a+n)).map ((additiveClosedSingleDerivedTopIso f hf a).hom.app L) ≫
      (additiveSingleDeshift D L a n).hom := by
  let E := Γ₀d D
  let F := Γd D
  let G := (derivedGlobalTopIso D).hom
  let K := (S D 0).obj L
  let J := H (a+n)
  let sh := ((DerivedCategory.Plus.singleFunctors (A D)).shiftIso (-a) a 0 (by omega) |>.app L).symm.hom
  let p := ((E.commShiftIso (-a : ℤ)).hom.app K)
  let q := ((F.commShiftIso (-a : ℤ)).hom.app K)
  let t := ((H 0).shiftIso (-a : ℤ) (a+n) n (by omega : -a+(a+n)=n)).hom
  let U := shiftFunctor (DerivedCategory.Plus Ab) (-a : ℤ)
  let V := shiftFunctor (DerivedCategory.Plus (A D)) (-a : ℤ)
  let b := (additiveClosedSingleDerivedIso f hf a).hom.app L
  let c := (additiveClosedSingleDerivedTopIso f hf a).hom.app L
  let e : Γ₀ D ≅ Γ D := Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology D) Ab isTerminalTop
  let : NatTrans.CommShift G ℤ := rightDerivedNatIso_commShift e
  have h₁ : J.map (U.map (G.app K)) ≫ t.app (F.obj K) =
      t.app (E.obj K) ≫ (H n).map (G.app K) := t.naturality _
  have h₂ : p ≫ U.map (G.app K) = G.app (V.obj K) ≫ q := NatTrans.shift_app_comm G (-a : ℤ) K
  have h₃ : E.map sh ≫ G.app (V.obj K) = G.app ((S D a).obj L) ≫ F.map sh := G.naturality sh
  have h₄ : b ≫ G.app ((S D a).obj L) = c := additiveClosedSingleDerivedIso_top f hf a L
  have hb : (additiveClosedSingleReadout f hf a n).hom.app L =
      J.map b ≫ J.map (E.map sh ≫ p) ≫ t.app (E.obj K) := by
    unfold additiveClosedSingleReadout
    simp only [NatIso.ofComponents_hom_app,Iso.trans_hom,Iso.symm_hom,Iso.app_hom,Functor.mapIso_hom,NatTrans.comp_app,
      Functor.isoWhiskerLeft_hom,Functor.isoWhiskerRight_hom,Functor.whiskerLeft_app,Functor.whiskerRight_app,
      Functor.associator_hom_app,Functor.associator_inv_app,Functor.map_id,Category.id_comp,Category.comp_id,
      Category.assoc,Functor.map_comp]
    rfl
  rw [hb]
  change (J.map b ≫ J.map (E.map sh ≫ p) ≫ t.app (E.obj K)) ≫ (H n).map (G.app K) =
    J.map c ≫ J.map (F.map sh ≫ q) ≫ t.app (F.obj K)
  have hx : E.map sh ≫ p ≫ U.map (G.app K) =
      G.app ((S D a).obj L) ≫ F.map sh ≫ q :=
    (congrArg (E.map sh ≫ ·) h₂).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) h₃).trans (Category.assoc _ _ _)))
  have hy : b ≫ (E.map sh ≫ p) ≫ U.map (G.app K) = c ≫ F.map sh ≫ q := by
    rw [Category.assoc,show E.map sh ≫ p ≫ U.map (G.app K) = _ from hx]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F.map sh ≫ q) h₄)
  calc
    _ = J.map (b ≫ (E.map sh ≫ p) ≫ U.map (G.app K)) ≫ t.app (F.obj K) := by
      simp only [J.map_comp,Category.assoc,h₁]
    _ = _ := by
      rw [hy]
      simp only [J.map_comp,Category.assoc]

#print axioms additiveClosedSingleReadout_top

end
end MumfordUpstream.AdditiveClosedSingleReadout
