import MumfordUpstream.RationalAdditivePushforwardGlobal
import MumfordUpstream.RationalOrdinaryBettiHomeomorphism

/-! Ordinary Betti pullback in the additive realization of a rational
constant line. -/

namespace MumfordUpstream.AdditiveRationalAbsoluteHomeomorphism

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves Mumford.CurveDerivedPushforward
open Mumford.CurveFiberStalk
open MumfordUpstream.RationalAdditivePushforwardGlobal MumfordUpstream.AdditiveOpenGlobalRectangle
open MumfordUpstream.RationalDerivedGlobalScalarDeck
open MumfordUpstream.RationalRegularDerivedTransport MumfordUpstream.RationalOrdinaryBettiHomeomorphism
open OAI.AlgebraicTopology.Cohomology.Singular OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3100000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Qm := ModuleCat.{0} ℚ
private abbrev UQ : Qm ⥤ Ab := forget₂ _ _
private abbrev R := RationalSheaves
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev F := rationalSheafForget
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward Ab f
local instance additiveRationalHomeoDerivedQ (X : TopCat.{0}) : HasDerivedCategory (R X) := HasDerivedCategory.standard _
local instance additiveRationalHomeoDerivedA (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance additiveRationalHomeoDerivedAb : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance additiveRationalHomeoDerivedMod : HasDerivedCategory Qm := HasDerivedCategory.standard _
local instance additiveRationalHomeoΓAdd (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩
local instance additiveRationalHomeoPAdd {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive := ⟨by intros; rfl⟩
local instance additiveRationalHomeoJAdd (X : TopCat.{0}) : (rationalGlobalSections X).Additive := by
  let S := (sheafSections (Opens.grothendieckTopology X) Qm).obj (Opposite.op (⊤ : Opens X))
  let : S.Additive := ⟨by intros; rfl⟩
  exact Functor.additive_of_iso (rationalGlobalSections_topIso X).symm

private abbrev G (X : TopCat.{0}) := (Γ X).rightDerivedFunctorPlus
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor Ab n
private abbrev B (X : TopCat.{0}) (n : ℤ) := G X ⋙ H n
private abbrev p {X Y : TopCat.{0}} (f : X ⟶ Y) := (P f).rightDerivedFunctorPlus
private abbrev D (X : TopCat.{0}) := (F X).rightDerivedFunctorPlus
private abbrev S (X : TopCat.{0}) := DerivedCategory.Plus.singleFunctor (A X) 0
private abbrev q (X : TopCat.{0}) := (F X).obj (constantRationalSheaf X)
private abbrev c := constantRationalComplex
private abbrev s (X : TopCat.{0}) := (S X).obj (q X)

def rationalConstantToAdditiveSingle (X : TopCat.{0}) : (D X).obj (c X) ≅ s X :=
  rightDerivedSingleTransport (F X) (Iso.refl (q X)) 0

def additiveRationalHomeomorphismSingle {X Y : TopCat.{0}} (e : X ≅ Y) :
    (p e.hom).obj (s X) ≅ s Y :=
  (p e.hom).mapIso (rationalConstantToAdditiveSingle X).symm ≪≫
    ((rationalSheafForgetDerivedPushforwardIso e.hom).app (c X)).symm ≪≫
    (D Y).mapIso (derivedRationalPushforwardConstantIso e) ≪≫ rationalConstantToAdditiveSingle Y

private abbrev I (X : TopCat.{0}) := injectiveResolution (constantRationalSheaf X)

/-- Absolute Betti cohomology read from the single additive rational
constant sheaf. -/
def additiveRationalAbsoluteBetti (X : TopCat.{0}) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X] (n : ℕ) :
    (B X n).obj (s X) ≅ UQ.obj (Basic.singularCohomology (ModuleCat.of ℚ ℚ) X n) :=
  (B X n).mapIso (rationalConstantToAdditiveSingle X).symm ≪≫
    rationalAdditiveGlobalCohomology X n (c X) ≪≫ UQ.mapIso (totalBettiSheafIso (𝟙 X) (I X) n).symm

theorem additiveRationalAbsoluteBetti_homeomorphism {X Y : TopCat.{0}}
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    [LocallyPathConnectedSpace Y] [StronglyLocallyContractibleSpace Y] [MetrizableSpace Y]
    (e : X ≅ Y) (n : ℕ) :
    (H n).map ((additiveDerivedSections_pushforwardIso e.hom).inv.app (s X) ≫
      (G Y).map (additiveRationalHomeomorphismSingle e).hom) ≫ (additiveRationalAbsoluteBetti Y n).hom =
    (additiveRationalAbsoluteBetti X n).hom ≫
      UQ.map (Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) e.inv n) := by
  let L := c X
  let T := (derivedRationalPushforward e.hom).obj L
  let Fd := D Y
  let σ := (additiveDerivedSections_pushforwardIso e.hom)
  let BX := B X n
  let BY := B Y n
  let gQ := rationalHypercohomology Y n
  let jX := (totalBettiSheafIso (𝟙 X) (I X) n).symm
  let jY := (totalBettiSheafIso (𝟙 Y) (I Y) n).symm
  let r := (derivedRationalPushforwardConstantIso e).hom
  let a := (hypercohomology_pushforwardIso e.hom n L)
  let k := (rationalSheafForgetDerivedPushforwardIso e.hom).app L
  let u := rationalConstantToAdditiveSingle X
  let v := rationalConstantToAdditiveSingle Y
  let bX := rationalAdditiveGlobalCohomology X n L
  let bY := rationalAdditiveGlobalCohomology Y n T
  let bY' := rationalAdditiveGlobalCohomology Y n (c Y)
  have hs₀ := rationalAdditivePushforwardCohomology e.hom n L
  have hs : (H n).map (σ.inv.app ((D X).obj L)) ≫ BY.map k.inv ≫ bY.hom =
      bX.hom ≫ UQ.map a.inv := by
    change BY.map k.inv ≫ bY.hom ≫ UQ.map a.hom =
      (H n).map (σ.hom.app ((D X).obj L)) ≫ bX.hom at hs₀
    let j := UQ.mapIso a
    let y := (H n).mapIso (σ.app ((D X).obj L))
    apply (cancel_mono j.hom).mp
    change (y.inv ≫ BY.map k.inv ≫ bY.hom) ≫ j.hom = (bX.hom ≫ j.inv) ≫ j.hom
    have h : BY.map k.inv ≫ bY.hom ≫ j.hom = y.hom ≫ bX.hom := hs₀
    simp only [Category.assoc,h,y.inv_hom_id_assoc,j.inv_hom_id]
    exact (Category.comp_id _).symm
  have hh : BY.map (Fd.map r) ≫ bY'.hom = bY.hom ≫ UQ.map (gQ.map r) := by
    let α := (rationalDerivedGlobalScalarIso Y).inv
    let β := (MumfordUpstream.DerivedExactCohomologyFunctor.derivedExactCohomologyNatIso UQ n).hom
    let J := derivedRationalGlobalSections Y
    let U := UQ.rightDerivedFunctorPlus
    have hα : (G Y).map (Fd.map r) ≫ α.app (c Y) =
      α.app T ≫ U.map (J.map r) := α.naturality r
    have hβ : (H n).map (U.map (J.map r)) ≫ β.app (J.obj (c Y)) =
      β.app (J.obj T) ≫ UQ.map (gQ.map r) := β.naturality (J.map r)
    change (H n).map ((G Y).map (Fd.map r)) ≫ (H n).map (α.app (c Y)) ≫ β.app (J.obj (c Y)) =
      ((H n).map (α.app T) ≫ β.app (J.obj T)) ≫ UQ.map (gQ.map r)
    rw [← (H n).map_comp_assoc,hα,(H n).map_comp_assoc,hβ,Category.assoc]
  have hn : (H n).map (σ.inv.app (s X)) ≫ BY.map ((p e.hom).map u.inv) =
      BX.map u.inv ≫ (H n).map (σ.inv.app ((D X).obj L)) := by
    change (H n).map (σ.inv.app (s X)) ≫ (H n).map ((G Y).map ((p e.hom).map u.inv)) =
      (H n).map ((G X).map u.inv) ≫ (H n).map (σ.inv.app ((D X).obj L))
    rw [← (H n).map_comp,← (H n).map_comp]
    exact congrArg (H n).map (σ.inv.naturality u.inv).symm
  let t := (DerivedCategory.Plus.homologyFunctor Qm (n : ℤ)).mapIso (regularDerivedSectionsHomeomorphism e)
  let w := Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) e.inv n
  have ht : t.hom ≫ jY.hom = jX.hom ≫ w := by
    have h := totalBettiSheafIso_homeomorphism e (I X) (I Y) (𝟙 X) (𝟙 Y) n
    change jX.inv ≫ t.hom = w ≫ jY.inv at h
    apply (cancel_epi jX.inv).mp
    rw [← Category.assoc,h,Category.assoc,jY.inv_hom_id,jX.inv_hom_id_assoc,Category.comp_id]
  have hu : a.inv ≫ gQ.map r = t.hom := by
    change _ = (DerivedCategory.Plus.homologyFunctor Qm (n : ℤ)).map
      (((derivedRationalGlobalSectionsPushforwardIso e).app L).inv ≫ (derivedRationalGlobalSections Y).map r)
    rw [Functor.map_comp]
    rfl
  change (H n).map (σ.inv.app (s X) ≫ (G Y).map
      ((p e.hom).map u.inv ≫ k.inv ≫ Fd.map r ≫ v.hom)) ≫
      (BY.map v.inv ≫ bY'.hom ≫ UQ.map jY.hom) =
    (BX.map u.inv ≫ bX.hom ≫ UQ.map jX.hom) ≫ UQ.map w
  simp only [Functor.map_comp,Category.assoc]
  change (H n).map (σ.inv.app (s X)) ≫ BY.map ((p e.hom).map u.inv) ≫ BY.map k.inv ≫
      BY.map (Fd.map r) ≫ BY.map v.hom ≫ BY.map v.inv ≫ bY'.hom ≫ UQ.map jY.hom =
    BX.map u.inv ≫ bX.hom ≫ UQ.map jX.hom ≫ UQ.map w
  have hv : BY.map v.hom ≫ BY.map v.inv ≫ bY'.hom ≫ UQ.map jY.hom = bY'.hom ≫ UQ.map jY.hom :=
    (BY.mapIso v).hom_inv_id_assoc _
  rw [hv]
  rw [reassoc_of% hn,reassoc_of% hh,reassoc_of% hs]
  rw [← UQ.map_comp_assoc,hu]
  have hfinal : UQ.map t.hom ≫ UQ.map jY.hom = UQ.map jX.hom ≫ UQ.map w :=
    (UQ.map_comp _ _).symm.trans ((congrArg UQ.map ht).trans (UQ.map_comp _ _))
  exact congrArg (fun m => BX.map u.inv ≫ bX.hom ≫ m) hfinal

#print axioms additiveRationalAbsoluteBetti_homeomorphism

end
end MumfordUpstream.AdditiveRationalAbsoluteHomeomorphism
