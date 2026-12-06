import MumfordUpstream.RationalAdditiveSingleDeshift
import MumfordUpstream.AdditiveClosedSingleReadout
import MumfordUpstream.CubicDeligneRestrictionNormalization

/-! Removing the normal degree on the closed divisor is compatible
with the rational and additive realizations of its constant line. -/

namespace MumfordUpstream.ClosedRationalNormalLineReadout

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves Mumford.CurveDerivedPushforward
open MumfordUpstream.RationalAdditivePushforwardGlobal MumfordUpstream.RationalDerivedGlobalScalarDeck
open MumfordUpstream.CubicSupportDeligneComparison
open MumfordUpstream.AdditiveClosedSingleReadout MumfordUpstream.AdditiveSingleShiftTransport
open MumfordUpstream.AdditiveOpenGlobalRectangle
open MumfordUpstream.AdditiveRationalAbsoluteHomeomorphism MumfordUpstream.RationalAdditiveSingleDeshift
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Qm := ModuleCat.{0} ℚ
private abbrev UQ : Qm ⥤ Ab := forget₂ _ _
private abbrev R := RationalSheaves
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev F := rationalSheafForget
private abbrev J := rationalGlobalSections
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := TopCat.Sheaf.pushforward Ab f
local instance rationalClosedNormalQDerived (X : TopCat.{0}) : HasDerivedCategory (R X) := HasDerivedCategory.standard _
local instance rationalClosedNormalADerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance rationalClosedNormalGroupDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance rationalClosedNormalModDerived : HasDerivedCategory Qm := HasDerivedCategory.standard _
local instance rationalClosedNormalGammaAdd (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩
local instance rationalClosedNormalPAdd {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive := ⟨by intros; rfl⟩
local instance rationalClosedNormalJAdd (X : TopCat.{0}) : (J X).Additive := by
  let S := (sheafSections (Opens.grothendieckTopology X) Qm).obj (Opposite.op (⊤ : Opens X))
  let : S.Additive := ⟨by intros; rfl⟩
  exact Functor.additive_of_iso (rationalGlobalSections_topIso X).symm

private abbrev Fd (X : TopCat.{0}) := (F X).rightDerivedFunctorPlus
private abbrev G (X : TopCat.{0}) := (Γ X).rightDerivedFunctorPlus
private abbrev Jd (X : TopCat.{0}) := (J X).rightDerivedFunctorPlus
private abbrev Rf {X Y : TopCat.{0}} (f : X ⟶ Y) := (P f).rightDerivedFunctorPlus
private abbrev H := DerivedCategory.Plus.homologyFunctor Ab
private abbrev Hr := DerivedCategory.Plus.homologyFunctor Qm
private abbrev B (X : TopCat.{0}) (n : ℤ) := G X ⋙ H n
private abbrev q (X : TopCat.{0}) := (F X).obj (constantRationalSheaf X)
private abbrev c := constantRationalComplex
private abbrev q₂ (X : TopCat.{0}) := (DerivedCategory.Plus.singleFunctor (R X) 2).obj (constantRationalSheaf X)
private abbrev a₂ (X : TopCat.{0}) := (DerivedCategory.Plus.singleFunctor (A X) 2).obj (q X)

variable {D X : TopCat.{0}} (i : D ⟶ X) (hi : Topology.IsClosedEmbedding i)

private abbrev T := (DerivedCategory.Plus.singleFunctor (R X) 2).obj
  ((rationalSheafPushforward i).obj (constantRationalSheaf D))
private abbrev S := (DerivedCategory.Plus.singleFunctor (A X) 2).obj ((P i).obj (q D))

/-- Read the underlying closed rational normal line using the shift of
the degree-zero normalization on the divisor. -/
def closedRationalNormalLineIso : (Fd X).obj (T i) ≅ S i :=
  (Fd X).mapIso (closedSingleTransport i hi).symm ≪≫
    (rationalSheafForgetDerivedPushforwardIso i).app (q₂ D) ≪≫
    (Rf i).mapIso (rationalAdditiveSingleTwoIso D) ≪≫
    (additiveClosedSingleTransport i hi 2).app (q D)

theorem closedRationalNormalLineIso_readout :
    (B X 6).map (closedRationalNormalLineIso i hi).hom ≫
      (H 6).map ((additiveClosedSingleDerivedTopIso i hi 2).hom.app (q D)) ≫
      (additiveSingleDeshift D (q D) 2 4).hom ≫
      (B D 4).map (rationalConstantToAdditiveSingle D).inv ≫
      (rationalAdditiveGlobalCohomology D 4 (c D)).hom =
    (rationalAdditiveGlobalCohomology X 6 (T i)).hom ≫
      UQ.map (rationalRegularDivisorCohomologyIso i hi).hom := by
  let w := (additiveClosedSingleTransport i hi 2).app (q D)
  let b := rationalAdditiveSingleTwoIso D
  let t := (closedSingleTransport i hi).inv
  let e := (rationalSheafForgetDerivedPushforwardIso i).app (q₂ D)
  let Z := (derivedRationalPushforward i).obj (q₂ D)
  let a := (additiveDerivedSections_pushforwardIso i).hom
  let Gx := G X
  let Gd := G D
  let h := H 6
  let BX := B X 6
  let BD := B D 6
  let z := (rationalAdditiveGlobalCohomology X 6 Z).hom
  let y := (rationalAdditiveGlobalCohomology D 6 (q₂ D)).hom
  let hq := (hypercohomology_pushforwardIso i 6 (q₂ D)).hom
  let j := (rationalHypercohomology X 6).map t
  have h₁ : (additiveClosedSingleDerivedTopIso i hi 2).hom.app (q D) =
      Gx.map w.inv ≫ a.app (a₂ D) := by
    simp only [additiveClosedSingleDerivedTopIso,Iso.symm_hom,Iso.trans_hom,NatTrans.comp_app,
      Functor.associator_hom_app,Functor.associator_inv_app,Functor.isoWhiskerRight_hom,
      Functor.isoWhiskerLeft_hom,Functor.whiskerRight_app,Functor.whiskerLeft_app,Category.id_comp,Category.comp_id]
    rfl
  have h₂ : BX.map ((Rf i).map b.hom) ≫ h.map (a.app (a₂ D)) =
      h.map (a.app ((Fd D).obj (q₂ D))) ≫ BD.map b.hom := by
    change h.map (Gx.map ((Rf i).map b.hom)) ≫ h.map (a.app (a₂ D)) =
      h.map (a.app _) ≫ h.map (Gd.map b.hom)
    rw [← h.map_comp,← h.map_comp]
    exact congrArg h.map (a.naturality b.hom)
  have h₃ : BX.map e.hom ≫ h.map (a.app ((Fd D).obj (q₂ D))) ≫ y = z ≫ UQ.map hq := by
    have h₀ := rationalAdditivePushforwardCohomology i 6 (q₂ D)
    change BX.map e.inv ≫ z ≫ UQ.map hq =
      h.map (a.app ((Fd D).obj (q₂ D))) ≫ y at h₀
    exact (congrArg (BX.map e.hom ≫ ·) h₀).symm.trans ((BX.mapIso e).hom_inv_id_assoc _)
  have hn : BX.map ((Fd X).map t) ≫ z = (rationalAdditiveGlobalCohomology X 6 (T i)).hom ≫ UQ.map j :=
    MumfordUpstream.DerivedGlobalScalarShift.scalarGlobalCohomologyIso_naturality
      (F X) (J X) (Γ X) UQ (rationalDerivedGlobalScalarIso X).symm 6 t
  let v := (rationalRegularDivisorCohomologyIso i hi).hom
  let d := (additiveSingleDeshift D (q D) 2 4).hom
  let g := (B D 4).map (rationalConstantToAdditiveSingle D).inv
  let c₀ := (rationalAdditiveGlobalCohomology D 4 (c D)).hom
  have h₄ := rationalAdditiveSingleDeshift D
  change BD.map b.hom ≫ d ≫ g ≫ c₀ = y ≫ _ at h₄
  change BX.map ((Fd X).map t ≫ e.hom ≫ (Rf i).map b.hom ≫ w.hom) ≫
    h.map ((additiveClosedSingleDerivedTopIso i hi 2).hom.app (q D)) ≫ d ≫ g ≫ c₀ = _
  rw [h₁]
  simp only [Functor.map_comp,Category.assoc]
  have hw : BX.map w.hom ≫ h.map (Gx.map w.inv) ≫ h.map (a.app (a₂ D)) =
      h.map (a.app (a₂ D)) :=
    (h.mapIso (Gx.mapIso w)).hom_inv_id_assoc _
  rw [reassoc_of% hw,reassoc_of% h₂,h₄,reassoc_of% h₃,reassoc_of% hn]
  rw [← UQ.map_comp_assoc,← UQ.map_comp]
  rfl

#print axioms closedRationalNormalLineIso_readout

end
end MumfordUpstream.ClosedRationalNormalLineReadout
