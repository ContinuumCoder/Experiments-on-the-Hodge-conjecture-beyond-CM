import MumfordUpstream.CubicFamilyIntrinsicImageDeck
import MumfordUpstream.CubicFamilySupportLine
import MumfordUpstream.CubicFamilyRegularOrientationDeck
import MumfordUpstream.CubicRegularAugmentationQuotient
import MumfordUpstream.RationalDeligneImageCohomologyDeck

/-! On the actual regular open, the support line and the lowest closed
Deligne sheaf have the same orientation and the same geometric pullback. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits Set TopologicalSpace Topology
open Mumford.CubicPlaneConfiguration Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open MumfordUpstream.DerivedDeligneImageAugmentation MumfordUpstream.RationalDeligneImageCohomologyDeck
open MumfordUpstream.RationalTopologicalDirectImage MumfordUpstream.RationalOrientationSheaf
open MumfordUpstream.DeligneImageRegularStalks
open MumfordUpstream.OpenDeckRestriction
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.LocalStalkQuasiIso.Constructions

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

private abbrev C := ModuleCat.{0} ℚ
private abbrev X := ambientTop
local instance regularDeligneDerived (Y : TopCat.{0}) : HasDerivedCategory (RationalSheaves Y) := HasDerivedCategory.standard _
local instance familyRegularDeligneAmbientDerived : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance regularDeligneHasSheafify (Y : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology Y) C := by
  have : PreservesFilteredColimitsOfSize.{0,0} (forget C) := preservesFilteredColimitsOfSize_of_univLE.{0,0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

private abbrev E : X ≅ X := TopCat.isoOfHomeo ambientSignHomeomorphism
private abbrev Z (q : CubicPlaneParameter) := cubicFamilyTop q
private abbrev U (q : CubicPlaneParameter) := cubicFamilyAmbientRegular q
private abbrev W (q : CubicPlaneParameter) := cubicFamilyAmbientRegularTop q
private abbrev j (q : CubicPlaneParameter) := cubicFamilyOpenInclusion q
private abbrev hj (q : CubicPlaneParameter) := cubicFamilyOpenInclusion_isOpenEmbedding q
private abbrev f (q : CubicPlaneParameter) := cubicFamilyClosedInclusion q
private abbrev S (q : CubicPlaneParameter) : Z q ≅ Z q := TopCat.isoOfHomeo (cubicFamilyFibreInvolution q)
private abbrev S₀ (q : CubicPlaneParameter) : cubicFamilyRegularTop q ≅ cubicFamilyRegularTop q := TopCat.isoOfHomeo (cubicFamilyOpenInvolution q)
private theorem hS (q : CubicPlaneParameter) : j q ≫ (S q).hom = (S₀ q).hom ≫ j q := rfl
private theorem hE (q : CubicPlaneParameter) : f q ≫ E.hom = (S q).hom ≫ f q := rfl
private abbrev deck (q : CubicPlaneParameter) : TopCat.of (U q) ≅ TopCat.of (U q) :=
  TopCat.isoOfHomeo (cubicFamilyAmbientRegularDeck q)
private abbrev R (q : CubicPlaneParameter) := TopCat.Sheaf.pullback C (U q).inclusion'
private abbrev P (q : CubicPlaneParameter) := rationalSheafPushforward (deck q).hom
private abbrev H := DerivedCategory.Plus.homologyFunctor (RationalSheaves X) 0
private abbrev N (q : CubicPlaneParameter) := cubicFamilyRelativeSheaf q 2
private abbrev L (q : CubicPlaneParameter) := H.obj (cubicFamilyClosedDeligneImage q)

abbrev cubicFamilyDeligneAugmentationH0 (q : CubicPlaneParameter) : constantRationalSheaf X ⟶ L q :=
  deligneImageAugmentationH0 (j q) (hj q) (f q) 4 (by decide)

private abbrev p (q : CubicPlaneParameter) := (R q).map (cubicFamilyOrientationMap q)
private abbrev a (q : CubicPlaneParameter) := (R q).map (cubicFamilyDeligneAugmentationH0 q)

private theorem augmentation_stalk_isIso (q : CubicPlaneParameter) (x : cubicFamilyRegularTop q) :
    IsIso ((rationalStalkFunctor (f q (j q x))).map (cubicFamilyDeligneAugmentationH0 q)) := by
  let V := rationalStalkFunctor (f q (j q x))
  let u := (Mumford.SingleDegreeNormalization.singleCohomologyIso (RationalSheaves X) 0).inv.app (constantRationalSheaf X)
  let v := H.map (cubicFamilyClosedImageAugmentation q)
  have hv : IsIso (V.map v) := deligneImageAugmentation_regular_stalk_isIso (j q) (hj q) (f q)
    (cubicFamilyClosedInclusion_isClosedEmbedding q) 4 (by decide) x
  change IsIso (V.map (u ≫ v))
  rw [V.map_comp]
  infer_instance

theorem cubicFamilyRegularOrientationQuotients (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) ⊆ range (movingSectionAmbientPoint q.rows q.2))
    (x : W q) : (IsIso ((rationalStalkFunctor x).map (p q)) ∧ IsIso ((rationalStalkFunctor x).map (a q))) ∨
      (IsZero ((rationalStalkFunctor x).obj ((R q).obj (N q))) ∧ IsZero ((rationalStalkFunctor x).obj ((R q).obj (L q)))) := by
  let k := (U q).inclusion'
  let e := stalkRationalPullbackIso k x
  by_cases hx : x.val ∈ range (f q)
  · obtain ⟨y,hy⟩ := hx
    have hyReg : y ∈ cubicFamilyOpen q := by
      change y.val ∉ range (movingSectionAmbientPoint q.rows q.2)
      exact (show y.val = x.val from hy) ▸ x.property
    let z : cubicFamilyRegularTop q := ⟨y,hyReg⟩
    have h₁ : IsIso ((rationalStalkFunctor (k x)).map (cubicFamilyOrientationMap q)) := by
      change IsIso ((rationalStalkFunctor x.val).map (cubicFamilyOrientationMap q))
      rw [← hy]
      exact cubicFamilyOrientationMap_stalk_isIso q y (fun h => hyReg (hJ h))
    have h₂ : IsIso ((rationalStalkFunctor (k x)).map (cubicFamilyDeligneAugmentationH0 q)) := by
      change IsIso ((rationalStalkFunctor x.val).map (cubicFamilyDeligneAugmentationH0 q))
      rw [← hy]
      exact augmentation_stalk_isIso q z
    exact .inl ⟨(NatIso.isIso_map_iff e _).mp h₁,(NatIso.isIso_map_iff e _).mp h₂⟩
  · exact .inr ⟨(e.app (N q)).isZero_iff.mp (cubicFamilyRelativeSheafStalk_isZero_off q 2 (k x) hx),
      (e.app (L q)).isZero_iff.mp (deligneImageCohomology_zero_off (j q) (hj q) (f q)
        (cubicFamilyClosedInclusion_isClosedEmbedding q) 4 (k x) hx)⟩

def cubicFamilyRegularDeligneOrientationIso (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) ⊆ range (movingSectionAmbientPoint q.rows q.2)) :
    (R q).obj (N q) ≅ (R q).obj (L q) := moduleSheafLocalQuotientIso (p q) (a q) (cubicFamilyRegularOrientationQuotients q hJ)

theorem cubicFamilyRegularDeligneOrientationIso_comm (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) ⊆ range (movingSectionAmbientPoint q.rows q.2)) :
    p q ≫ (cubicFamilyRegularDeligneOrientationIso q hJ).hom = a q := moduleSheafLocalQuotientIso_comm _ _ _

theorem cubicFamilyRegularNormalOrientation_epi (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) ⊆ range (movingSectionAmbientPoint q.rows q.2)) :
    Epi (p q) := moduleSheaf_localQuotient_epi _ _ (cubicFamilyRegularOrientationQuotients q hJ)

private abbrev η (q : CubicPlaneParameter) := openDeckTopologicalPullbackIso (U q) E (deck q) (cubicFamilyAmbientRegularDeck_square q)
private abbrev Ndeck (q : CubicPlaneParameter) := cubicFamilyRelativeSheafDeck q
private abbrev Ldeck (q : CubicPlaneParameter) := deligneImageCohomologyDeck (j q) (hj q) (f q) 4 (S₀ q) (S q) E (hS q) (hE q)

/-- On the actual regular open, the support-to-Deligne orientation
comparison intertwines the geometric involutions of both sheaves. -/
theorem cubicFamilyRegularDeligneOrientationIso_deck (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) ⊆ range (movingSectionAmbientPoint q.rows q.2)) :
    let v := (cubicFamilyRegularDeligneOrientationIso q hJ).hom
    let u := (R q).map (Ndeck q) ≫ (η q).hom.app (N q)
    let w := (R q).map (Ldeck q) ≫ (η q).hom.app (L q)
    v ≫ w = u ≫ (P q).map v := by
  intro v u w
  let c := (R q).map (constantSheafRestriction E.hom) ≫ (η q).hom.app (constantRationalSheaf X)
  have h₁ : p q ≫ u = c ≫ (P q).map (p q) := by
    simpa only [u,c,Category.assoc] using cubicFamilyRegularOrientationMap_deck q
  have ha := deligneImageAugmentationH0_deck (j q) (hj q) (f q) 4 (S₀ q) (S q) E (hS q) (hE q) (by decide)
  have hn : (R q).map ((rationalSheafPushforward E.hom).map (cubicFamilyDeligneAugmentationH0 q)) ≫
      (η q).hom.app (L q) = (η q).hom.app (constantRationalSheaf X) ≫ (P q).map (a q) :=
    (η q).hom.naturality (cubicFamilyDeligneAugmentationH0 q)
  have h₂ : a q ≫ w = c ≫ (P q).map (a q) := by
    change (R q).map (cubicFamilyDeligneAugmentationH0 q) ≫
      (R q).map (Ldeck q) ≫ (η q).hom.app (L q) = _
    rw [← Category.assoc,← Functor.map_comp,ha,Functor.map_comp,Category.assoc]
    change (R q).map (constantSheafRestriction E.hom) ≫
      ((R q).map ((rationalSheafPushforward E.hom).map (cubicFamilyDeligneAugmentationH0 q)) ≫
        (η q).hom.app (L q)) = _
    exact (congrArg ((R q).map (constantSheafRestriction E.hom) ≫ ·) hn).trans (Category.assoc _ _ _).symm
  let : Epi (p q) := cubicFamilyRegularNormalOrientation_epi q hJ
  have hv : p q ≫ v = a q := cubicFamilyRegularDeligneOrientationIso_comm q hJ
  have hpv : (P q).map (p q) ≫ (P q).map v = (P q).map (a q) :=
    ((P q).map_comp (p q) v).symm.trans (congrArg (P q).map hv)
  apply (cancel_epi (p q)).mp
  calc
    _ = a q ≫ w := by rw [← Category.assoc,hv]
    _ = c ≫ (P q).map (a q) := h₂
    _ = c ≫ ((P q).map (p q) ≫ (P q).map v) := congrArg (c ≫ ·) hpv.symm
    _ = (c ≫ (P q).map (p q)) ≫ (P q).map v := (Category.assoc _ _ _).symm
    _ = (p q ≫ u) ≫ (P q).map v := congrArg (· ≫ (P q).map v) h₁.symm
    _ = _ := Category.assoc _ _ _

#print axioms cubicFamilyRegularDeligneOrientationIso_comm
#print axioms cubicFamilyRegularNormalOrientation_epi
#print axioms cubicFamilyRegularDeligneOrientationIso_deck

end

end MumfordUpstream.CubicAmbientTopology
