import MumfordUpstream.CubicFamilyNormalizedSupportDeck
import MumfordUpstream.CubicFamilyOrdinarySupportKernel

/-! The covering involution on intrinsic intersection cohomology agrees
with the ordinary relative Betti pullback on the two-point germ kernel. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Set
open Mumford.CubicPlaneConfiguration Mumford.DeligneIntersectionComplex
open MumfordUpstream.CubicSupportExcision MumfordUpstream.NativeSupportInjectiveModel
open MumfordUpstream.AdditiveGlobalDeck MumfordUpstream.AmbientBettiComparison
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

private abbrev X := ambientTop
private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℚ
private abbrev V : C ⥤ Ab := forget₂ _ _
private abbrev E : X ≅ X := TopCat.isoOfHomeo ambientSignHomeomorphism
private abbrev P := TopCat.Sheaf.pushforward Ab E.hom
private abbrev A (Y : TopCat.{0}) := Y.Sheaf Ab
private abbrev Γ := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
local instance intrinsicOrdinaryAsDerived (Y : TopCat.{0}) : HasDerivedCategory (A Y) := HasDerivedCategory.standard _
local instance intrinsicOrdinaryAmbientDerived : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance intrinsicOrdinaryAbDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance intrinsicOrdinaryPAdditive : P.Additive where map_add := by intros; rfl
local instance intrinsicOrdinarySectionsAdditive : Γ.Additive :=
  FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor_additive (X := X)

private abbrev H := DerivedCategory.Plus.homologyFunctor Ab 6
private abbrev R := Γ.rightDerivedFunctorPlus
private abbrev S (q : CubicPlaneParameter) := ((DerivedCategory.Plus.TStructure.t (C := A X)).truncLE 5).obj
  (supportedInjectiveModel X (cubicFamilyComplement q))
private abbrev D := cubicFamilyShiftedAdditiveImage
private abbrev θ := additiveDerivedGlobalPushforwardIso E
private abbrev σ (q : CubicPlaneParameter) := (cubicFamilyDerivedSupportTruncDeckIso q 5).hom
private abbrev δ := cubicFamilyShiftedAdditiveDeck

variable (q : CubicPlaneParameter)
variable (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) = range (movingSectionAmbientPoint q.rows q.2))

private def ambientImageIso : H.obj (R.obj (S q)) ≅ H.obj (R.obj (D q)) :=
  H.mapIso (R.mapIso (cubicFamilyNormalizedSupportDeligneIso q hJ))

private theorem ambientImageIso_deck : cubicFamilyLowerSupportDeck q 6 5 ≫ (ambientImageIso q hJ).hom =
    (ambientImageIso q hJ).hom ≫ cubicFamilyShiftedAdditiveH6Deck q := by
  let a := (cubicFamilyNormalizedSupportDeligneIso q hJ).hom
  let G := P.rightDerivedFunctorPlus
  have h := cubicFamilyNormalizedSupportDeligneIso_deck q hJ
  have hn : θ.hom.app (S q) ≫ R.map a = R.map (G.map a) ≫ θ.hom.app (D q) := (θ.hom.naturality a).symm
  have hG : (R.map (σ q) ≫ θ.hom.app (S q)) ≫ R.map a = R.map a ≫ (R.map (δ q) ≫ θ.hom.app (D q)) := by
    calc
      _ = R.map (σ q) ≫ (θ.hom.app (S q) ≫ R.map a) := Category.assoc _ _ _
      _ = R.map (σ q ≫ G.map a) ≫ θ.hom.app (D q) := by rw [hn,R.map_comp,Category.assoc]
      _ = _ := by rw [← h,R.map_comp,Category.assoc]
  exact (H.map_comp _ _).symm.trans ((congrArg H.map hG).trans (H.map_comp _ _))

private def supportToIH : H.obj (R.obj (S q)) ≅ V.obj (cubicFamilyIntersectionCohomology q 4) :=
  ambientImageIso q hJ ≪≫ cubicFamilyShiftedAdditiveH6Iso q

private theorem supportToIH_deck (x : H.obj (R.obj (S q))) :
    (supportToIH q hJ).hom (cubicFamilyLowerSupportDeck q 6 5 x) =
      cubicFamilyIH4Sign q ((supportToIH q hJ).hom x) := by
  let a := (ambientImageIso q hJ).hom
  let b := (cubicFamilyShiftedAdditiveH6Iso q).hom
  have h := ConcreteCategory.congr_hom (ambientImageIso_deck q hJ) x
  change a (cubicFamilyLowerSupportDeck q 6 5 x) = cubicFamilyShiftedAdditiveH6Deck q (a x) at h
  change b (a (cubicFamilyLowerSupportDeck q 6 5 x)) = cubicFamilyIH4Sign q (b (a x))
  rw [h,cubicFamilyShiftedAdditiveH6Iso_deck]

/-- The orientation-normalized comparison with the actual ordinary point kernel. -/
def cubicFamilyIH4OrdinaryPointKernelDeckEquiv : cubicFamilyIntersectionCohomology q 4 ≃ₗ[ℚ] cubicFamilyOrdinaryPointKernel q :=
  (rationalIsoOfAdditiveIso ((supportToIH q hJ).symm ≪≫ cubicFamilyLowerSupportOrdinaryKernelIso q (le_of_eq hJ))).toLinearEquiv

/-- The intrinsically defined action is the geometric pullback on the
ordinary point kernel, uniformly on the certified parameter open. -/
theorem cubicFamilyIH4OrdinaryPointKernelDeckEquiv_deck (x : cubicFamilyIntersectionCohomology q 4) :
    (cubicFamilyIH4OrdinaryPointKernelDeckEquiv q hJ (cubicFamilyIH4Sign q x)).val =
      cubicFamilyRelativeDeck q 6 (cubicFamilyIH4OrdinaryPointKernelDeckEquiv q hJ x).val := by
  let a := supportToIH q hJ
  let b := (cubicFamilyLowerSupportOrdinaryKernelIso q (le_of_eq hJ)).hom
  have h : a.inv (cubicFamilyIH4Sign q x) = cubicFamilyLowerSupportDeck q 6 5 (a.inv x) := by
    apply (ConcreteCategory.bijective_of_isIso a.hom).injective
    rw [Iso.inv_hom_id_apply,supportToIH_deck,Iso.inv_hom_id_apply]
  change (b (a.inv (cubicFamilyIH4Sign q x))).val = cubicFamilyRelativeDeck q 6 (b (a.inv x)).val
  rw [h]
  exact cubicFamilyLowerSupportOrdinaryKernelIso_deck q (le_of_eq hJ) (a.inv x)

#print axioms cubicFamilyIH4OrdinaryPointKernelDeckEquiv_deck

end

end MumfordUpstream.CubicAmbientTopology
