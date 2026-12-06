import MumfordUpstream.AdditiveOpenGlobalRectangle
import MumfordUpstream.DerivedCompositeShift
import MumfordUpstream.DerivedExactCoefficientGlobalSquare
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-! Comparison of the normal degree shift with ordinary topological
direct image, using the actual derived global-section shift. -/

namespace MumfordUpstream.AdditiveSingleShiftTransport

open CategoryTheory CategoryTheory.Functor TopologicalSpace
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.AdditiveOpenGlobalRectangle MumfordUpstream.DerivedCompositeShift
open MumfordUpstream.DerivedExactCoefficientGlobalSquare
open MumfordUpstream.ZariskiLowDegreeLeray
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward Ab f

local instance additiveSingleShiftAbDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance additiveSingleShiftSheafDerived (X : TopCat.{0}) : HasDerivedCategory (A X) :=
  HasDerivedCategory.standard _
local instance additiveSingleShiftΓAdd (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩
local instance additiveSingleShiftPAdd {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive := ⟨by intros; rfl⟩
local instance (priority := 2000) additiveSingleShiftDerivedShift {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
    (F : C ⥤ D) [F.Additive] : F.rightDerivedFunctorPlus.CommShift ℤ :=
  Functor.instCommShiftPlusRightDerivedFunctorPlusInt F
local instance additiveSingleShiftPInjective {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (P f).PreservesInjectiveObjects := sheafPushforward_preservesInjectiveObjects f

private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor Ab n
private abbrev R {X Y : TopCat.{0}} (f : X ⟶ Y) := (P f).rightDerivedFunctorPlus
private abbrev G (X : TopCat.{0}) := (Γ X).rightDerivedFunctorPlus
private abbrev I (X : TopCat.{0}) (n : ℤ) := DerivedCategory.Plus.singleFunctor (A X) n

private def degreeShift {X : TopCat.{0}} (L : A X) (k : ℤ) :
    (I X k).obj L ≅ ((I X 0).obj L)⟦(-k : ℤ)⟧ :=
  ((((DerivedCategory.Plus.singleFunctors (A X)).shiftIso (-k : ℤ) k 0 (by omega)).app L)).symm

/-- A degree-zero transport of a single sheaf also transports the same
coefficient sheaf placed in normal degree k. -/
def shiftSingleTransport {X Y : TopCat.{0}} (f : X ⟶ Y) {L : A X} {M : A Y}
    (a : (R f).obj ((I X 0).obj L) ≅ (I Y 0).obj M) (k : ℤ) :
    (R f).obj ((I X k).obj L) ≅ (I Y k).obj M :=
  (R f).mapIso (degreeShift L k) ≪≫
    ((R f).commShiftIso (-k : ℤ)).app ((I X 0).obj L) ≪≫
    (shiftFunctor _ (-k : ℤ)).mapIso a ≪≫ (degreeShift M k).symm

/-- Removing the normal shift on ordinary additive cohomology. -/
def additiveSingleDeshift (X : TopCat.{0}) (L : A X) (k n : ℤ) :
    (H (k+n)).obj ((G X).obj ((I X k).obj L)) ≅ (H n).obj ((G X).obj ((I X 0).obj L)) :=
  (H (k+n)).mapIso ((G X).mapIso (degreeShift L k) ≪≫
    ((G X).commShiftIso (-k : ℤ)).app ((I X 0).obj L)) ≪≫
    ((H 0).shiftIso (-k : ℤ) (k+n) n (by omega)).app ((G X).obj ((I X 0).obj L))

private theorem directImageComparison_shift {X Y : TopCat.{0}} (f : X ⟶ Y) :
    NatTrans.CommShift (additiveDerivedSections_pushforwardIso f).hom ℤ := by
  let F := P f
  let J := Γ Y
  change NatTrans.CommShift (rightDerivedCompositionIsoOfPreservesInjectives F J).inv ℤ
  have h := rightDerivedCompositeComparison_commShift F J (F ⋙ J) (Iso.refl (F ⋙ J))
  simpa only [Iso.trans_hom,Iso.symm_hom,rightDerivedNatIso_refl_hom,Category.comp_id] using h

/-- One can remove the normal degree on either side of a shifted
closed-line transport without changing the induced ordinary class. -/
theorem additiveSingleDeshift_transport {X Y : TopCat.{0}} (f : X ⟶ Y) {L : A X} {M : A Y}
    (a : (R f).obj ((I X 0).obj L) ≅ (I Y 0).obj M) (k n : ℤ) :
    let θ := (additiveDerivedSections_pushforwardIso f).hom
    (H (k+n)).map ((G Y).map (shiftSingleTransport f a k).hom) ≫
      (additiveSingleDeshift Y M k n).hom =
    (H (k+n)).map (θ.app ((I X k).obj L)) ≫
      (additiveSingleDeshift X L k n).hom ≫ (H n).map
        ((additiveDerivedSections_pushforwardIso f).inv.app ((I X 0).obj L) ≫ (G Y).map a.hom) := by
  intro θ
  let GX := G X
  let GY := G Y
  let Rf := R f
  let U := (I X 0).obj L
  let V := (I Y 0).obj M
  let h := H (k+n)
  let j := H n
  let SX := shiftFunctor (DerivedCategory.Plus (A X)) (-k : ℤ)
  let SY := shiftFunctor (DerivedCategory.Plus (A Y)) (-k : ℤ)
  let S := shiftFunctor (DerivedCategory.Plus Ab) (-k : ℤ)
  let t := ((H 0).shiftIso (-k : ℤ) (k+n) n (by omega : -k+(k+n)=n)).hom
  let D := (degreeShift L k).hom
  let E := (degreeShift M k).hom
  let Rshift := ((Rf.commShiftIso (-k : ℤ)).hom.app U)
  let Gshift := ((GY.commShiftIso (-k : ℤ)).hom)
  let Xshift := ((GX.commShiftIso (-k : ℤ)).hom)
  let v := (additiveDerivedSections_pushforwardIso f).app U
  let : NatTrans.CommShift θ ℤ := directImageComparison_shift f
  have hθ : GY.map Rshift ≫ Gshift.app (Rf.obj U) ≫ S.map v.hom =
      θ.app (SX.obj U) ≫ Xshift.app U := by
    let g : Rf ⋙ GY ⟶ GX := θ
    let : NatTrans.CommShift g ℤ := directImageComparison_shift f
    have hg := NatTrans.shift_app_comm g (-k : ℤ) U
    rw [Functor.commShiftIso_comp_hom_app] at hg
    exact (Category.assoc _ _ _).symm.trans hg
  have hD : GY.map (Rf.map D) ≫ θ.app (SX.obj U) =
      θ.app ((I X k).obj L) ≫ GX.map D := θ.naturality D
  have ha : GY.map (SY.map a.hom) ≫ Gshift.app V =
      Gshift.app (Rf.obj U) ≫ S.map (GY.map a.hom) := Gshift.naturality a.hom
  have hT : h.map (S.map (v.inv ≫ GY.map a.hom)) ≫ t.app (GY.obj V) =
      t.app (GX.obj U) ≫ j.map (v.inv ≫ GY.map a.hom) := t.naturality _
  have hA : GY.map Rshift ≫ Gshift.app (Rf.obj U) ≫ S.map (GY.map a.hom) =
      θ.app (SX.obj U) ≫ Xshift.app U ≫ S.map (v.inv ≫ GY.map a.hom) := by
    rw [S.map_comp]
    simpa only [Category.assoc,Iso.hom_inv_id_map_assoc] using
      congrArg (· ≫ S.map v.inv ≫ S.map (GY.map a.hom)) hθ
  have hB : GY.map (Rf.map D ≫ Rshift ≫ SY.map a.hom ≫ (degreeShift M k).inv) ≫
        (GY.map E ≫ Gshift.app V) =
      θ.app ((I X k).obj L) ≫ GX.map D ≫ Xshift.app U ≫ S.map (v.inv ≫ GY.map a.hom) := by
    calc
      _ = GY.map (Rf.map D) ≫ GY.map Rshift ≫ GY.map (SY.map a.hom) ≫ Gshift.app V := by
        dsimp only [E]
        simp only [GY.map_comp,Category.assoc,Iso.inv_hom_id_map_assoc]
      _ = GY.map (Rf.map D) ≫ GY.map Rshift ≫ Gshift.app (Rf.obj U) ≫ S.map (GY.map a.hom) :=
        congrArg (fun f => GY.map (Rf.map D) ≫ GY.map Rshift ≫ f) ha
      _ = GY.map (Rf.map D) ≫ θ.app (SX.obj U) ≫ Xshift.app U ≫ S.map (v.inv ≫ GY.map a.hom) :=
        congrArg (GY.map (Rf.map D) ≫ ·) hA
      _ = _ := (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ Xshift.app U ≫ S.map (v.inv ≫ GY.map a.hom)) hD).trans (Category.assoc _ _ _))
  change h.map (GY.map (Rf.map D ≫ Rshift ≫ SY.map a.hom ≫ (degreeShift M k).inv)) ≫
      h.map (GY.map E ≫ Gshift.app V) ≫ t.app (GY.obj V) =
    h.map (θ.app ((I X k).obj L)) ≫ h.map (GX.map D ≫ Xshift.app U) ≫
      t.app (GX.obj U) ≫ j.map (v.inv ≫ GY.map a.hom)
  rw [← h.map_comp_assoc,hB]
  simp only [h.map_comp,Category.assoc]
  rw [hT]

#print axioms additiveSingleDeshift_transport

end
end MumfordUpstream.AdditiveSingleShiftTransport
