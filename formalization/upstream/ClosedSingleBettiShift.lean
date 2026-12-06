import MumfordUpstream.ClosedLocallyConstantBettiReadout
import MumfordUpstream.AdditiveClosedSingleTransportShift
import MumfordUpstream.OrdinaryLocalizationOrientationShift
import MumfordUpstream.SingleCohomologyShiftCoherence

/-! Comparing normal degrees one and two in the same ordinary Betti
readout of a closed coefficient sheaf. -/

namespace MumfordUpstream.AdditiveClosedSingleReadout

open CategoryTheory CategoryTheory.Functor TopologicalSpace
open MumfordUpstream.DerivedCompositeShift MumfordUpstream.ClosedGlobalTopNaturality
open MumfordUpstream.AdditiveOpenGlobalRectangle MumfordUpstream.AdditiveSingleShiftTransport
open MumfordUpstream.DerivedExactCoefficientGlobalSquare MumfordUpstream.ZariskiLowDegreeLeray
open MumfordUpstream.DerivedPushforwardCoefficient Mumford.DeligneIntersectionComplex
open MumfordUpstream.SingleCohomologyShiftCoherence MumfordUpstream.ComplexSupportInjective
open MumfordUpstream.ClosedLocallyConstantBettiReadout
open OAI.AlgebraicTopology.Sheaf
open OAI.AlgebraicTopology.Cohomology.Singular.ChartLocalContractible
open OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantSheaf
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev P {D X : TopCat.{0}} (f : D ⟶ X) := TopCat.Sheaf.pushforward Ab f
local instance closedStepSheafDerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance closedStepGroupDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance closedStepΓAdd (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩
local instance closedStepPAdd {D X : TopCat.{0}} (f : D ⟶ X) : (P f).Additive := ⟨by intros; rfl⟩
local instance closedStepPInjective {D X : TopCat.{0}} (f : D ⟶ X) : (P f).PreservesInjectiveObjects :=
  sheafPushforward_preservesInjectiveObjects f
local instance (priority := 2000) closedStepDerivedShift {C D : Type*} [Category C] [Category D]
    [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
    (F : C ⥤ D) [F.Additive] : F.rightDerivedFunctorPlus.CommShift ℤ :=
  Functor.instCommShiftPlusRightDerivedFunctorPlusInt F

private abbrev S (X : TopCat.{0}) := DerivedCategory.Plus.singleFunctors (A X)
private abbrev R {D X : TopCat.{0}} (f : D ⟶ X) := (P f).rightDerivedFunctorPlus
private abbrev G (X : TopCat.{0}) := (Γ X).rightDerivedFunctorPlus
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor Ab n
private abbrev SR (X : TopCat.{0}) := (S X).postcomp (G X)
private abbrev C (X : TopCat.{0}) (k : ℤ) (L : A X) := ((S X).functor k).obj L
private abbrev δ (X : TopCat.{0}) (L : A X) := ((S X).shiftIso (1 : ℤ) 1 2 (by decide)).inv.app L
private abbrev t (X : TopCat.{0}) (L : A X) (n : ℤ) :=
  singleCohomologyShift (SR X) (H 0) 1 1 2 n (1+n) (by decide) rfl L

private theorem shiftTopComparison {D X : TopCat.{0}} (f : D ⟶ X) :
    NatTrans.CommShift (additiveDerivedSections_pushforwardIso f).hom ℤ := by
  let J := Γ X
  change NatTrans.CommShift (rightDerivedCompositionIsoOfPreservesInjectives (P f) J).inv ℤ
  have h := rightDerivedCompositeComparison_commShift (P f) J ((P f) ⋙ J) (Iso.refl ((P f) ⋙ J))
  simpa only [Iso.trans_hom, Iso.symm_hom, rightDerivedNatIso_refl_hom, Category.comp_id] using h

private abbrev a {D X : TopCat.{0}} (f : D ⟶ X) (hf : Topology.IsClosedEmbedding f)
    (L : A D) (k : ℤ) := (additiveClosedSingleDerivedTopIso f hf k).hom.app L

private theorem topSingle_hom {D X : TopCat.{0}} (f : D ⟶ X) (hf : Topology.IsClosedEmbedding f)
    (L : A D) (k : ℤ) :
    a f hf L k = (G X).map ((additiveClosedSingleTransport f hf k).inv.app L) ≫
      (additiveDerivedSections_pushforwardIso f).hom.app (C D k L) := by
  unfold a additiveClosedSingleDerivedTopIso
  simp only [Iso.trans_hom,Iso.symm_hom,NatTrans.comp_app,Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom,Functor.whiskerLeft_app,Functor.whiskerRight_app,
    Functor.associator_hom_app,Functor.associator_inv_app,Category.id_comp,Category.comp_id]

private theorem t_hom (X : TopCat.{0}) (L : A X) (n : ℤ) :
    (t X L n).hom = (H n).map ((G X).map (δ X L) ≫
      ((G X).commShiftIso (1 : ℤ)).hom.app (C X 2 L)) ≫
      ((H 0).shiftIso (1 : ℤ) n (1+n) rfl).hom.app ((G X).obj (C X 2 L)) := by
  simp only [t,singleCohomologyShift,Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom,Iso.app_inv,
    SingleFunctors.postcomp_shiftIso_inv_app,Iso.app_hom]
  rfl

private theorem t_eq (X : TopCat.{0}) (L : A X) (n : ℤ) :
    (t X L n).hom = (ordinaryLocalizationClosedLineShift L n).hom := by
  rw [t_hom]
  change (H n).map ((G X).map (δ X L) ≫ ((G X).commShiftIso (1 : ℤ)).hom.app (C X 2 L)) ≫ _ =
    (H n).map ((G X).map (δ X L)) ≫
      ((H n).map (((G X).commShiftIso (1 : ℤ)).hom.app (C X 2 L)) ≫ _)
  rw [(H n).map_comp, Category.assoc]
  rfl

private theorem topShift_of_transport {D X : TopCat.{0}} (f : D ⟶ X) (hf : Topology.IsClosedEmbedding f)
    (L : A D) (n : ℤ)
    (hu : δ X ((P f).obj L) ≫
        (shiftFunctor _ (1 : ℤ)).map ((additiveClosedSingleTransport f hf 2).inv.app L) ≫
        ((R f).commShiftIso (1 : ℤ)).inv.app (C D 2 L) =
      (additiveClosedSingleTransport f hf 1).inv.app L ≫ (R f).map (δ D L)) :
    (t X ((P f).obj L) n).hom ≫ (H (1+n)).map (a f hf L 2) =
      (H n).map (a f hf L 1) ≫ (t D L n).hom := by
  let v := (additiveDerivedSections_pushforwardIso f).hom
  let RX := R f
  let GX := G X
  let GD := G D
  let T := shiftFunctor (DerivedCategory.Plus Ab) (1 : ℤ)
  let s := ((H 0).shiftIso (1 : ℤ) n (1+n) rfl).hom
  let A₂ := C D 2 L
  let B₂ := C X 2 ((P f).obj L)
  let u₂ := (additiveClosedSingleTransport f hf 2).inv.app L
  let u₁ := (additiveClosedSingleTransport f hf 1).inv.app L
  let cX := (GX.commShiftIso (1 : ℤ)).hom
  let cD := (GD.commShiftIso (1 : ℤ)).hom
  let cR := (RX.commShiftIso (1 : ℤ)).app A₂
  let : NatTrans.CommShift v ℤ := shiftTopComparison f
  have hv := NatTrans.shift_app_comm v (1 : ℤ) A₂
  rw [Functor.commShiftIso_comp_hom_app] at hv
  have hv' : cX.app (RX.obj A₂) ≫ T.map (v.app A₂) =
      GX.map cR.inv ≫ v.app (A₂⟦(1 : ℤ)⟧) ≫ cD.app A₂ := by
    apply (cancel_epi (GX.map cR.hom)).mp
    rw [← Category.assoc (GX.map cR.hom), ← GX.map_comp_assoc,
      cR.hom_inv_id,GX.map_id,Category.id_comp]
    exact hv
  have hX : cX.app B₂ ≫ T.map (GX.map u₂) = GX.map (u₂⟦(1 : ℤ)⟧') ≫ cX.app (RX.obj A₂) :=
    (cX.naturality u₂).symm
  have hV : GX.map (RX.map (δ D L)) ≫ v.app (A₂⟦(1 : ℤ)⟧) =
      v.app (C D 1 L) ≫ GD.map (δ D L) := v.naturality (δ D L)
  have h₀ : GX.map (δ X ((P f).obj L)) ≫ cX.app B₂ ≫ T.map (a f hf L 2) =
      a f hf L 1 ≫ GD.map (δ D L) ≫ cD.app A₂ := by
    have h₂ : a f hf L 2 = GX.map u₂ ≫ v.app A₂ := topSingle_hom f hf L 2
    have h₁ : a f hf L 1 = GX.map u₁ ≫ v.app (C D 1 L) := topSingle_hom f hf L 1
    rw [h₂,h₁,T.map_comp]
    simp only [Category.assoc,reassoc_of% hX,hv']
    have he : (δ X ((P f).obj L) ≫ (u₂⟦(1 : ℤ)⟧')) ≫ cR.inv =
        u₁ ≫ RX.map (δ D L) := (Category.assoc _ _ _).trans hu
    rw [← GX.map_comp_assoc, ← GX.map_comp_assoc, he, GX.map_comp_assoc, reassoc_of% hV]
  have hs : (H n).map (T.map (a f hf L 2)) ≫ s.app (GD.obj A₂) =
      s.app (GX.obj B₂) ≫ (H (1+n)).map (a f hf L 2) := s.naturality _
  rw [t_hom, t_hom]
  change ((H n).map (GX.map (δ X ((P f).obj L)) ≫ cX.app B₂) ≫ s.app (GX.obj B₂)) ≫
      (H (1+n)).map (a f hf L 2) =
    (H n).map (a f hf L 1) ≫ (H n).map (GD.map (δ D L) ≫ cD.app A₂) ≫ s.app (GD.obj A₂)
  rw [Category.assoc, ← hs,← (H n).map_comp_assoc]
  simp only [Category.assoc,h₀,(H n).map_comp]

theorem additiveClosedSingleReadout_step_of_transport {D X : TopCat.{0}}
    (f : D ⟶ X) (hf : Topology.IsClosedEmbedding f) (L : A D)
    (hu : δ X ((P f).obj L) ≫
        (shiftFunctor _ (1 : ℤ)).map ((additiveClosedSingleTransport f hf 2).inv.app L) ≫
        ((R f).commShiftIso (1 : ℤ)).inv.app (C D 2 L) =
      (additiveClosedSingleTransport f hf 1).inv.app L ≫ (R f).map (δ D L)) :
    (ordinaryLocalizationClosedLineShift (X := X) ((P f).obj L) 5).hom ≫
      (additiveClosedSingleReadout f hf 2 4).hom.app L =
    (additiveClosedSingleReadout f hf 1 4).hom.app L := by
  let u := (derivedGlobalTopIso D).hom.app (C D 0 L)
  have hD (k : ℤ) : (additiveSingleDeshift D L k 4).hom =
      (singleCohomologyShift (SR D) (H 0) (-k) k 0 (k+4) 4 (by omega) (by omega) L).hom := by
    simp only [additiveSingleDeshift,singleCohomologyShift,Iso.trans_hom,Functor.mapIso_hom,
      Iso.symm_hom,Iso.app_inv,Iso.app_hom,SingleFunctors.postcomp_shiftIso_inv_app]
    rfl
  have hC : (t D L 5).hom ≫ (additiveSingleDeshift D L 2 4).hom =
      (additiveSingleDeshift D L 1 4).hom := by
    simp only [hD,t]
    exact singleCohomologyShift_comp (SR D) (H 0) 1 (-2) (-1) 1 2 0
      5 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) L
  apply (cancel_mono ((H 4).map u)).mp
  rw [Category.assoc, additiveClosedSingleReadout_top, additiveClosedSingleReadout_top, ← t_eq]
  change (t X ((P f).obj L) 5).hom ≫ (H 6).map (a f hf L 2) ≫
      (additiveSingleDeshift D L 2 4).hom =
    (H 5).map (a f hf L 1) ≫ (additiveSingleDeshift D L 1 4).hom
  have h := topShift_of_transport f hf L 5 hu
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (additiveSingleDeshift D L 2 4).hom) h).trans
      ((Category.assoc _ _ _).trans (congrArg ((H 5).map (a f hf L 1) ≫ ·) hC)))

#print axioms additiveClosedSingleReadout_step_of_transport

theorem closedComplexLocallyConstantBetti_step_of_transport {D X : TopCat.{0}}
    [LocallyPathConnectedSpace D] [StronglyLocallyContractibleSpace D] [MetrizableSpace D]
    (f : D ⟶ X) (hf : Topology.IsClosedEmbedding f)
    (hu : let L := (sheafForget D).obj (locallyConstantSheaf D)
      δ X ((P f).obj L) ≫
        (shiftFunctor _ (1 : ℤ)).map ((additiveClosedSingleTransport f hf 2).inv.app L) ≫
        ((R f).commShiftIso (1 : ℤ)).inv.app (C D 2 L) =
      (additiveClosedSingleTransport f hf 1).inv.app L ≫ (R f).map (δ D L)) :
    closedComplexLocallyConstantBetti f hf 1 4 =
      closedComplexLocallyConstantBetti f hf 2 4 ≪≫
        (ordinaryLocalizationClosedLineShift (X := X)
          ((P f).obj ((sheafForget D).obj (locallyConstantSheaf D))) 5).symm := by
  let L := (sheafForget D).obj (locallyConstantSheaf D)
  let t := ordinaryLocalizationClosedLineShift (X := X) ((P f).obj L) 5
  let β₁ := closedComplexLocallyConstantBetti f hf 1 4
  let β₂ := closedComplexLocallyConstantBetti f hf 2 4
  let j₁ := (additiveClosedSingleReadout f hf 1 4).app L
  let j₂ := (additiveClosedSingleReadout f hf 2 4).app L
  let ζ := (MumfordUpstream.complexBettiToLocallyConstant D 4).hom
  let z := (MumfordUpstream.LocallyConstantAbsoluteTarget.additiveAbsoluteTargetIso (Iso.refl L) 4).inv
  have h : t.hom ≫ j₂.hom = j₁.hom := additiveClosedSingleReadout_step_of_transport f hf L hu
  have h₁ : β₁.hom ≫ j₁.hom = ζ ≫ z := by
    change ((ζ ≫ z) ≫ j₁.inv) ≫ j₁.hom = _
    exact (Category.assoc _ _ _).trans
      ((congrArg ((ζ ≫ z) ≫ ·) j₁.inv_hom_id).trans (Category.comp_id _))
  have h₂ : β₂.hom ≫ j₂.hom = ζ ≫ z := by
    change ((ζ ≫ z) ≫ j₂.inv) ≫ j₂.hom = _
    exact (Category.assoc _ _ _).trans
      ((congrArg ((ζ ≫ z) ≫ ·) j₂.inv_hom_id).trans (Category.comp_id _))
  apply Iso.ext
  change β₁.hom = β₂.hom ≫ t.inv
  apply (cancel_mono (t.hom ≫ j₂.hom)).mp
  exact ((congrArg (β₁.hom ≫ ·) h).trans h₁).trans
    (h₂.symm.trans ((congrArg (β₂.hom ≫ ·) (t.inv_hom_id_assoc j₂.hom)).symm.trans
      (Category.assoc _ _ _).symm))

#print axioms closedComplexLocallyConstantBetti_step_of_transport

theorem closedComplexLocallyConstantBetti_step {D X : TopCat.{0}}
    [LocallyPathConnectedSpace D] [StronglyLocallyContractibleSpace D] [MetrizableSpace D]
    (f : D ⟶ X) (hf : Topology.IsClosedEmbedding f) :
    closedComplexLocallyConstantBetti f hf 1 4 =
      closedComplexLocallyConstantBetti f hf 2 4 ≪≫
        (ordinaryLocalizationClosedLineShift (X := X)
          ((P f).obj ((sheafForget D).obj (locallyConstantSheaf D))) 5).symm := by
  apply closedComplexLocallyConstantBetti_step_of_transport f hf
  simpa only [δ, MumfordUpstream.DerivedSingleShiftOne.derivedSingleShiftOne] using
    (additiveClosedSingleTransport_shiftOne_inv f hf ((sheafForget D).obj (locallyConstantSheaf D)))

#print axioms closedComplexLocallyConstantBetti_step

end
end MumfordUpstream.AdditiveClosedSingleReadout
