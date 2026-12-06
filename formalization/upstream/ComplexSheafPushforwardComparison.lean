import MumfordUpstream.ComplexSheafUnderlyingHypercohomology
import MumfordUpstream.DerivedPushforwardCoefficient
import MumfordUpstream.ZariskiLowDegreeLeray
import OAI.AlgebraicGeometry.Comparison.Betti.TopologicalSheafPullback
import OAI.AlgebraicGeometry.Comparison.Betti.Sheaf.PushforwardInjective

/-! Forgetting complex scalars commutes with derived direct image and
derived global sections along the actual continuous map. -/

namespace MumfordUpstream.ComplexSheafPushforwardComparison

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open MumfordUpstream.DerivedPushforwardCoefficient
open MumfordUpstream.DerivedExactCoefficientGlobalSquare
open MumfordUpstream.DerivedExactCohomologyFunctor Mumford.DeligneIntersectionComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Sheaf.PushforwardInjective.Cech

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

private abbrev C := ModuleCat.{0} ℂ
private abbrev B := AddCommGrpCat.{0}
private abbrev K : C ⥤ B := forget₂ _ _
private abbrev J (T : TopCat.{0}) := Opens.grothendieckTopology T
private abbrev CSh (T : TopCat.{0}) := Sheaf (J T) C
private abbrev BSh (T : TopCat.{0}) := Sheaf (J T) B
private abbrev CΓ (T : TopCat.{0}) : CSh T ⥤ C := Sheaf.Γ (J T) C
private abbrev BΓ (T : TopCat.{0}) : BSh T ⥤ B := Sheaf.Γ (J T) B
private abbrev U := complexSheafUnderlying

set_option allowUnsafeReducibility true in
attribute [local reducible] complexSheafUnderlying TopCat.Sheaf

local instance (T : TopCat.{0}) : HasDerivedCategory.{1} (CSh T) := HasDerivedCategory.standard _
local instance (T : TopCat.{0}) : HasDerivedCategory.{1} (BSh T) := HasDerivedCategory.standard _
local instance (T : TopCat.{0}) : HasDerivedCategory.{1} (TopCat.Sheaf B T) := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} C := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} B := HasDerivedCategory.standard _
local instance (T : TopCat.{0}) : (CΓ T).Additive := (constantSheafΓAdj (J T) C).right_adjoint_additive
local instance (T : TopCat.{0}) : (BΓ T).Additive := (constantSheafΓAdj (J T) B).right_adjoint_additive
local instance (T : TopCat.{0}) : (U T).Additive := complexSheafUnderlying_additive T
local instance (T : TopCat.{0}) : ((BΓ T : TopCat.Sheaf B T ⥤ B)).Additive :=
  (constantSheafΓAdj (J T) B).right_adjoint_additive

variable {X Y : TopCat.{0}} (f : X ⟶ Y)

private abbrev P := TopologicalSheafPullback.sheafDirectImage f
private abbrev S := TopCat.Sheaf.pushforward B f
local instance : (S f).Additive := ⟨by intros; rfl⟩
local instance : (S f).PreservesInjectiveObjects :=
  MumfordUpstream.ZariskiLowDegreeLeray.sheafPushforward_preservesInjectiveObjects f
local instance underlyingPushforwardCompAdditive : (U X ⋙ S f).Additive := ⟨by intros; rfl⟩

private def cTop (T : TopCat.{0}) : CΓ T ≅ (sheafSections (J T) C).obj (op ⊤) :=
  Sheaf.ΓNatIsoSheafSections (J T) C isTerminalTop
private def bTop (T : TopCat.{0}) : BΓ T ≅ (sheafSections (J T) B).obj (op ⊤) :=
  Sheaf.ΓNatIsoSheafSections (J T) B isTerminalTop

def complexPushforwardSectionsIso : P f ⋙ CΓ Y ≅ CΓ X :=
  Functor.isoWhiskerLeft (P f) (cTop Y) ≪≫ Iso.refl _ ≪≫ (cTop X).symm

def additivePushforwardSectionsIso : S f ⋙ BΓ Y ≅ BΓ X :=
  Functor.isoWhiskerLeft (S f) (bTop Y) ≪≫ Iso.refl _ ≪≫ (bTop X).symm

/-- The pushforward of a sheaf gives its original sections on preimages,
and the change of scalars leaves each such additive group unchanged. -/
def pushforwardUnderlyingIso : P f ⋙ U Y ≅ U X ⋙ S f :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)

private theorem forgetSectionsIso_hom (T : TopCat.{0}) (A : CSh T) :
    (forgetSectionsIso T).hom.app A = K.map ((cTop T).hom.app A) ≫ (bTop T).inv.app (U T |>.obj A) := by
  unfold forgetSectionsIso
  simp only [Iso.trans_hom,NatTrans.comp_app,Functor.isoWhiskerRight_hom,Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app,Functor.whiskerRight_app,NatIso.ofComponents_hom_app,Iso.refl_hom,Category.id_comp]
  rfl

theorem pushforwardUnderlying_global (A : CSh X) :
    K.map ((complexPushforwardSectionsIso f).hom.app A) ≫ (forgetSectionsIso X).hom.app A =
      (forgetSectionsIso Y).hom.app ((P f).obj A) ≫ (BΓ Y).map ((pushforwardUnderlyingIso f).hom.app A) ≫
      (additivePushforwardSectionsIso f).hom.app ((U X).obj A) := by
  rw [forgetSectionsIso_hom,forgetSectionsIso_hom]
  let c := (cTop X).app A
  let b := (bTop Y).app ((S f).obj ((U X).obj A))
  let c' := (cTop Y).app ((P f).obj A)
  let b' := (bTop X).app ((U X).obj A)
  have hc : (complexPushforwardSectionsIso f).hom.app A = c'.hom ≫ c.inv := by
    change c'.hom ≫ 𝟙 _ ≫ c.inv = _
    rw [Category.id_comp]
  have hb : (additivePushforwardSectionsIso f).hom.app ((U X).obj A) = b.hom ≫ b'.inv := by
    change b.hom ≫ 𝟙 _ ≫ b'.inv = _
    rw [Category.id_comp]
  have hp : (pushforwardUnderlyingIso f).hom.app A =
      (𝟙 ((S f).obj ((U X).obj A))) := rfl
  have hID := (BΓ Y).map_id ((S f).obj ((U X).obj A))
  rw [hc,hb,hp,hID]
  simp only [Category.assoc,Category.id_comp]
  change K.map (c'.hom ≫ c.inv) ≫ K.map c.hom ≫ b'.inv =
    K.map c'.hom ≫ b.inv ≫ b.hom ≫ b'.inv
  simp only [Functor.map_comp,Category.assoc,Iso.inv_hom_id_assoc,← K.map_comp_assoc,Iso.inv_hom_id,
    K.map_id,Category.id_comp]

/-- The commutative comparison for the actual derived pushforward along
the given continuous map. -/
theorem derivedComplexPushforward_global (A : DerivedCategory.Plus (CSh X)) :
    K.rightDerivedFunctorPlus.map
      ((derivedPushSectionsIso (P f) (CΓ Y) (CΓ X) (complexPushforwardSectionsIso f)).hom.app A) ≫
      (forgetDerivedSectionsIso X).hom.app A =
      (forgetDerivedSectionsIso Y).hom.app ((P f).rightDerivedFunctorPlus.obj A) ≫
        (BΓ Y).rightDerivedFunctorPlus.map
          ((derivedPushCoefficientIso (P f) (S f) (U X) (U Y) (pushforwardUnderlyingIso f)).hom.app A) ≫
        (derivedPushSectionsIso (S f) (BΓ Y) (BΓ X) (additivePushforwardSectionsIso f)).hom.app
          ((U X).rightDerivedFunctorPlus.obj A) :=
  derivedPushforwardGammaSquare (P f) (S f) (U X) (U Y) (pushforwardUnderlyingIso f)
    (CΓ X) (CΓ Y) (BΓ X) (BΓ Y) K (complexPushforwardSectionsIso f) (additivePushforwardSectionsIso f)
    (forgetSectionsIso X) (forgetSectionsIso Y) (pushforwardUnderlying_global f) A

private abbrev Q (A : Type*) [Category A] [Abelian A] [HasDerivedCategory A] :=
  DerivedCategory.Plus.Q (C := A)

/-- The additive cochain morphism is the original morphism of sections,
with the termwise pushforward comparison. -/
def underlyingCochainToPushforward {A : CochainComplex.Plus (CSh Y)}
    {L : CochainComplex.Plus (CSh X)} (m : A ⟶ (P f).mapCochainComplexPlus.obj L) :
    (U Y).mapCochainComplexPlus.obj A ⟶
      (S f).mapCochainComplexPlus.obj ((U X).mapCochainComplexPlus.obj L) :=
  (U Y).mapCochainComplexPlus.map m ≫
    (mapCochainComplexPlusCompNatIso (P f) (U Y) (pushforwardUnderlyingIso f)).hom.app L

theorem underlyingCochainToPushforward_postcomp {A : CochainComplex.Plus (CSh Y)}
    {L M : CochainComplex.Plus (CSh X)} (m : A ⟶ (P f).mapCochainComplexPlus.obj L) (c : L ⟶ M) :
    underlyingCochainToPushforward f (m ≫ (P f).mapCochainComplexPlus.map c) =
      underlyingCochainToPushforward f m ≫
        (S f).mapCochainComplexPlus.map ((U X).mapCochainComplexPlus.map c) := by
  let e := (mapCochainComplexPlusCompNatIso (P f) (U Y) (pushforwardUnderlyingIso f)).hom
  have h : (U Y).mapCochainComplexPlus.map ((P f).mapCochainComplexPlus.map c) ≫ e.app M =
      e.app L ≫ (S f).mapCochainComplexPlus.map ((U X).mapCochainComplexPlus.map c) := e.naturality c
  change _ ≫ e.app M = (_ ≫ e.app L) ≫ _
  rw [Functor.map_comp,Category.assoc,Category.assoc,h]

private abbrev pushComplexToDerived {A : CochainComplex.Plus (CSh Y)}
    {L : CochainComplex.Plus (CSh X)} (m : A ⟶ (P f).mapCochainComplexPlus.obj L) :=
  (Q (CSh Y)).map m ≫ (P f).rightDerivedFunctorPlusUnit.app L

private abbrev pushAdditiveToDerived {A : CochainComplex.Plus (CSh Y)}
    {L : CochainComplex.Plus (CSh X)} (m : A ⟶ (P f).mapCochainComplexPlus.obj L) :=
  (Q (BSh Y)).map (underlyingCochainToPushforward f m) ≫
    (S f).rightDerivedFunctorPlusUnit.app ((U X).mapCochainComplexPlus.obj L)

private theorem derivedUnderlyingPushforward_unit {A : CochainComplex.Plus (CSh Y)}
    {L : CochainComplex.Plus (CSh X)} (m : A ⟶ (P f).mapCochainComplexPlus.obj L) :
    let u := (U Y).rightDerivedFunctorPlusUnit.app A
    let v := (U X).rightDerivedFunctorPlusUnit.app L
    let χ := (derivedPushCoefficientIso (P f) (S f) (U X) (U Y) (pushforwardUnderlyingIso f)).hom
    u ≫ (U Y).rightDerivedFunctorPlus.map (pushComplexToDerived f m) ≫ χ.app ((Q (CSh X)).obj L) =
      pushAdditiveToDerived f m ≫ (S f).rightDerivedFunctorPlus.map v := by
  dsimp only
  let P₀ := P f
  let P₁ := S f
  let A' := (P₀.mapCochainComplexPlus.obj L)
  let QY := Q (CSh Y)
  let QB := Q (BSh Y)
  let u := (U Y).rightDerivedFunctorPlusUnit
  let r := (U Y).rightDerivedFunctorPlus
  let χ := (derivedPushCoefficientIso P₀ P₁ (U X) (U Y) (pushforwardUnderlyingIso f)).hom
  let a := (mapCochainComplexPlusCompNatIso P₀ (U Y) (pushforwardUnderlyingIso f)).hom.app L
  have hM : u.app A ≫ r.map (QY.map m) = QB.map ((U Y).mapCochainComplexPlus.map m) ≫ u.app A' :=
    (u.naturality m).symm
  have hL : u.app A' ≫ r.map (P₀.rightDerivedFunctorPlusUnit.app L) ≫ χ.app ((Q (CSh X)).obj L) =
      QB.map a ≫ (P₁.rightDerivedFunctorPlusUnit.app ((U X).mapCochainComplexPlus.obj L)) ≫
        P₁.rightDerivedFunctorPlus.map ((U X).rightDerivedFunctorPlusUnit.app L) :=
    derivedPushCoefficientIso_unit P₀ P₁ (U X) (U Y) (pushforwardUnderlyingIso f) L
  change u.app A ≫ r.map (QY.map m ≫ P₀.rightDerivedFunctorPlusUnit.app L) ≫ χ.app _ = _
  rw [r.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hM,hL]
  simp only [underlyingCochainToPushforward,Functor.map_comp,Category.assoc]
  rfl

/-- The map of complex derived sections along a specified cochain
morphism into direct image. -/
def complexGlobalPushforwardMap {A : CochainComplex.Plus (CSh Y)}
    {L : CochainComplex.Plus (CSh X)} (m : A ⟶ (P f).mapCochainComplexPlus.obj L) :=
  (CΓ Y).rightDerivedFunctorPlus.map (pushComplexToDerived f m) ≫
    (derivedPushSectionsIso (P f) (CΓ Y) (CΓ X) (complexPushforwardSectionsIso f)).hom.app
      ((Q (CSh X)).obj L)

/-- The same global map computed on the additive cochain complexes. -/
def additiveGlobalPushforwardMap {A : CochainComplex.Plus (CSh Y)}
    {L : CochainComplex.Plus (CSh X)} (m : A ⟶ (P f).mapCochainComplexPlus.obj L) :=
  (BΓ Y).rightDerivedFunctorPlus.map (pushAdditiveToDerived f m) ≫
    (derivedPushSectionsIso (S f) (BΓ Y) (BΓ X) (additivePushforwardSectionsIso f)).hom.app
      ((Q (BSh X)).obj ((U X).mapCochainComplexPlus.obj L))

private theorem derivedUnderlyingGlobalPushforward {A : CochainComplex.Plus (CSh Y)}
    {L : CochainComplex.Plus (CSh X)} (m : A ⟶ (P f).mapCochainComplexPlus.obj L) :
    let u := @asIso _ _ _ _ ((U Y).rightDerivedFunctorPlusUnit.app A) (isIso_rightDerivedUnit_of_exact (U Y) A)
    let v := @asIso _ _ _ _ ((U X).rightDerivedFunctorPlusUnit.app L) (isIso_rightDerivedUnit_of_exact (U X) L)
    K.rightDerivedFunctorPlus.map (complexGlobalPushforwardMap f m) ≫
        (forgetDerivedSectionsIso X).hom.app ((Q (CSh X)).obj L) ≫ (BΓ X).rightDerivedFunctorPlus.map v.inv =
      (forgetDerivedSectionsIso Y).hom.app ((Q (CSh Y)).obj A) ≫
        (BΓ Y).rightDerivedFunctorPlus.map u.inv ≫ additiveGlobalPushforwardMap f m := by
  dsimp only
  let u := @asIso _ _ _ _ ((U Y).rightDerivedFunctorPlusUnit.app A) (isIso_rightDerivedUnit_of_exact (U Y) A)
  let v := @asIso _ _ _ _ ((U X).rightDerivedFunctorPlusUnit.app L) (isIso_rightDerivedUnit_of_exact (U X) L)
  let C₀ := (CΓ Y).rightDerivedFunctorPlus
  let A₀ := (BΓ Y).rightDerivedFunctorPlus
  let A₁ := (BΓ X).rightDerivedFunctorPlus
  let F := K.rightDerivedFunctorPlus
  let R := (U Y).rightDerivedFunctorPlus
  let I := (S f).rightDerivedFunctorPlus
  let p := pushComplexToDerived f m
  let q := pushAdditiveToDerived f m
  let X₀ := (Q (CSh X)).obj L
  let Y₀ := (Q (CSh Y)).obj A
  let a := (derivedPushSectionsIso (P f) (CΓ Y) (CΓ X) (complexPushforwardSectionsIso f)).hom
  let b := (derivedPushSectionsIso (S f) (BΓ Y) (BΓ X) (additivePushforwardSectionsIso f)).hom
  let e := (forgetDerivedSectionsIso Y).hom
  let e' := (forgetDerivedSectionsIso X).hom
  let t := (derivedPushCoefficientIso (P f) (S f) (U X) (U Y) (pushforwardUnderlyingIso f)).hom
  have hp : R.map p ≫ t.app X₀ = u.inv ≫ q ≫ I.map v.hom := by
    apply (cancel_epi u.hom).mp
    rw [u.hom_inv_id_assoc]
    exact derivedUnderlyingPushforward_unit f m
  have hE : F.map (C₀.map p) ≫ e.app ((P f).rightDerivedFunctorPlus.obj X₀) =
      e.app Y₀ ≫ A₀.map (R.map p) := e.naturality p
  have hB : A₀.map (I.map v.hom) ≫ b.app ((U X).rightDerivedFunctorPlus.obj X₀) =
      b.app ((Q (BSh X)).obj ((U X).mapCochainComplexPlus.obj L)) ≫ A₁.map v.hom :=
    b.naturality v.hom
  have hS := derivedComplexPushforward_global f X₀
  change F.map (C₀.map p ≫ a.app X₀) ≫ e'.app X₀ ≫ A₁.map v.inv =
    e.app Y₀ ≫ A₀.map u.inv ≫ A₀.map q ≫
      b.app ((Q (BSh X)).obj ((U X).mapCochainComplexPlus.obj L))
  rw [F.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hS,reassoc_of% hE,← A₀.map_comp_assoc,hp]
  simp only [A₀.map_comp,Category.assoc]
  have hId := A₁.map_id (((U X).mapCochainComplexPlus ⋙ Q (BSh X)).obj L)
  rw [reassoc_of% hB,← A₁.map_comp,v.hom_inv_id,hId]
  have hEnd := Category.comp_id
    (b.app ((Q (BSh X)).obj ((U X).mapCochainComplexPlus.obj L)))
  exact congrArg (fun w => e.app Y₀ ≫ A₀.map u.inv ≫ A₀.map q ≫ w) hEnd

/-- Comparing the ordinary and additive hypercohomology of the same
cochain map, with both actual direct images. -/
theorem complexUnderlyingHypercohomologyIso_pushforward {A : CochainComplex.Plus (CSh Y)}
    {L : CochainComplex.Plus (CSh X)} (m : A ⟶ (P f).mapCochainComplexPlus.obj L) (n : ℤ) :
    K.map ((DerivedCategory.Plus.homologyFunctor C n).map (complexGlobalPushforwardMap f m)) ≫
        (complexUnderlyingHypercohomologyIso X L n).hom =
      (complexUnderlyingHypercohomologyIso Y A n).hom ≫
        (DerivedCategory.Plus.homologyFunctor B n).map (additiveGlobalPushforwardMap f m) := by
  let H := DerivedCategory.Plus.homologyFunctor C n
  let J := DerivedCategory.Plus.homologyFunctor B n
  let a := (Q (CSh Y)).obj A
  let l := (Q (CSh X)).obj L
  let u := @asIso _ _ _ _ ((U Y).rightDerivedFunctorPlusUnit.app A) (isIso_rightDerivedUnit_of_exact (U Y) A)
  let v := @asIso _ _ _ _ ((U X).rightDerivedFunctorPlusUnit.app L) (isIso_rightDerivedUnit_of_exact (U X) L)
  let ξ := (derivedExactCohomologyNatIso K n).inv
  let z := complexGlobalPushforwardMap f m
  let z' := additiveGlobalPushforwardMap f m
  let e := (forgetDerivedSectionsIso Y).hom.app a
  let e' := (forgetDerivedSectionsIso X).hom.app l
  let r := (BΓ Y).rightDerivedFunctorPlus.map u.inv
  let r' := (BΓ X).rightDerivedFunctorPlus.map v.inv
  have h := derivedUnderlyingGlobalPushforward f m
  change K.map (H.map z) ≫ ξ.app ((CΓ X).rightDerivedFunctorPlus.obj l) ≫ J.map (e' ≫ r') =
    (ξ.app ((CΓ Y).rightDerivedFunctorPlus.obj a) ≫ J.map (e ≫ r)) ≫ J.map z'
  rw [reassoc_of% (ξ.naturality z),← J.map_comp]
  simp only [Category.assoc,← J.map_comp]
  exact congrArg (fun a' => ξ.app ((CΓ Y).rightDerivedFunctorPlus.obj a) ≫ J.map a') h

/-- Evaluating the actual derived pushforward commutes with changing
coefficients, for a prescribed complex-linear readout. -/
theorem complexUnderlyingHypercohomologyIso_pushforward_readout {A : CochainComplex.Plus (CSh Y)}
    {L : CochainComplex.Plus (CSh X)} (m : A ⟶ (P f).mapCochainComplexPlus.obj L) (n : ℤ)
    (x : (DerivedCategory.Plus.Q ⋙ (CΓ Y).rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor C n).obj A)
    (y : (DerivedCategory.Plus.Q ⋙ (CΓ X).rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor C n).obj L)
    (h : (DerivedCategory.Plus.homologyFunctor C n).map (complexGlobalPushforwardMap f m) x = y) :
    (DerivedCategory.Plus.homologyFunctor B n).map (additiveGlobalPushforwardMap f m)
        ((complexUnderlyingHypercohomologyIso Y A n).hom x) =
      (complexUnderlyingHypercohomologyIso X L n).hom y := by
  have h' := ConcreteCategory.congr_hom (complexUnderlyingHypercohomologyIso_pushforward f m n) x
  let e := (complexUnderlyingHypercohomologyIso X L n).hom
  exact h'.symm.trans (congrArg e h)

#print axioms derivedUnderlyingPushforward_unit
#print axioms derivedUnderlyingGlobalPushforward
#print axioms complexUnderlyingHypercohomologyIso_pushforward
#print axioms complexUnderlyingHypercohomologyIso_pushforward_readout
#print axioms underlyingCochainToPushforward_postcomp

#print axioms derivedComplexPushforward_global

end
end MumfordUpstream.ComplexSheafPushforwardComparison
