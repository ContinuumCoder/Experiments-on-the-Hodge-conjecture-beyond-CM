import MumfordUpstream.BettiPushforward
import MumfordUpstream.ExternalCupKoszul
import MumfordUpstream.GeometricCorrespondences
import OAI.AlgebraicGeometry.Albanese.Construction.SegreClosed
import OAI.AlgebraicGeometry.CycleClass.Thom.Integral.ProductModels
import OAI.AlgebraicGeometry.Cycles.Functoriality.SupportClass
import OAI.AlgebraicTopology.Kunneth.Add

/-! # Exterior products of rational cycles on native projective products -/

namespace Mumford.GeometricCorrespondences

open CategoryTheory CategoryTheory.Limits OAI.AlgebraicGeometry OAI.AlgebraicTopology
open CartesianMonoidalCategory
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.HodgeConjecture.CMReduction.IntegralPresentation.CM.Construction
open Mumford.ExternalCupKoszul
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The Segre presentation of the actual projective product over ℂ. -/
abbrev nativeProduct (X Y : Variety) : Variety :=
  Albanese.Construction.SegreClosed.tensorIntegralProjectiveVariety X Y

abbrev nativeProductFst (X Y : Variety) : (nativeProduct X Y).toOver ⟶ X.toOver :=
  fst X.toOver Y.toOver

abbrev nativeProductSnd (X Y : Variety) : (nativeProduct X Y).toOver ⟶ Y.toOver :=
  snd X.toOver Y.toOver

abbrev nativeProductLimit (X Y : Variety) :
    IsLimit (BinaryFan.mk (nativeProductFst X Y) (nativeProductSnd X Y)) :=
  tensorProductIsBinaryProduct X.toOver Y.toOver

theorem nativeProduct_dim (X Y : Variety) :
    (nativeProduct X Y).complexDimension = X.complexDimension + Y.complexDimension :=
  CycleClass.Thom.Integral.ProductModels.Constructions.integralProduct_complexDimension X Y (nativeProduct X Y)
    (nativeProductFst X Y) (nativeProductSnd X Y) (nativeProductLimit X Y) 0 0
    (Cycles.Functoriality.Support.Construction.fullCycleSupport X)
    (Cycles.Functoriality.Support.Construction.fullCycleSupport Y)

/-- The native product is path-connected whenever both factors are. This
also applies to a projective product presented by a different scheme model. -/
theorem projectiveProduct_pathConnected {X Y P : Variety} [PathConnectedSpace X.analyticSpace]
    [PathConnectedSpace Y.analyticSpace] (f : P.toOver ⟶ X.toOver) (g : P.toOver ⟶ Y.toOver)
    (hprod : IsLimit (BinaryFan.mk f g)) : PathConnectedSpace P.analyticSpace := by
  let e := Kunneth.Add.Construction.productPointHomeomorph
    (X := X.presentation) (Y := Y.presentation) (Z := P.presentation) f g hprod
  exact e.symm.surjective.pathConnectedSpace e.symm.continuous

/-- Complex points of the Segre product with their actual product topology. -/
def nativeProductPointIso (X Y : Variety) :
    TopCat.of (X.analyticSpace × Y.analyticSpace) ≅ TopCat.of (nativeProduct X Y).analyticSpace :=
  (Kunneth.Add.Construction.productPointIso
    (X := X.presentation) (Y := Y.presentation) (Z := (nativeProduct X Y).presentation)
    (nativeProductFst X Y) (nativeProductSnd X Y) (nativeProductLimit X Y)).symm

theorem nativeProductPointIso_fst (X Y : Variety) :
    (nativeProductPointIso X Y).hom ≫ Mumford.Betti.pointsMap (nativeProductFst X Y) =
      TopCat.prodFst (X := TopCat.of X.analyticSpace) (Y := TopCat.of Y.analyticSpace) := by
  let e := (nativeProductPointIso X Y).symm
  have h : e.hom ≫ TopCat.prodFst (X := TopCat.of X.analyticSpace) (Y := TopCat.of Y.analyticSpace) =
      Mumford.Betti.pointsMap (nativeProductFst X Y) :=
    Kunneth.Add.Construction.productPointIso_fst _ _ (nativeProductLimit X Y)
  change e.inv ≫ _ = _
  rw [← h, ← Category.assoc, e.inv_hom_id, Category.id_comp]

theorem nativeProductPointIso_snd (X Y : Variety) :
    (nativeProductPointIso X Y).hom ≫ Mumford.Betti.pointsMap (nativeProductSnd X Y) =
      TopCat.prodSnd (X := TopCat.of X.analyticSpace) (Y := TopCat.of Y.analyticSpace) := by
  let e := (nativeProductPointIso X Y).symm
  have h : e.hom ≫ TopCat.prodSnd (X := TopCat.of X.analyticSpace) (Y := TopCat.of Y.analyticSpace) =
      Mumford.Betti.pointsMap (nativeProductSnd X Y) :=
    Kunneth.Add.Construction.productPointIso_snd _ _ (nativeProductLimit X Y)
  change e.inv ≫ _ = _
  rw [← h, ← Category.assoc, e.inv_hom_id, Category.id_comp]

private def asPresentationCycle (X : Variety) (p : ℕ) (z : RationalDimensionCycle X p) :
    X.presentation.RationalDimensionCycle p :=
  (X.presentation.componentDimensionCycleEquiv p).symm
    (fun C => (DimensionCycle.isoLinearEquiv ℚ (integralComponentIso X C) p).symm z)

private theorem asPresentationCycle_class (X : Variety) (p : ℕ) (z : RationalDimensionCycle X p) :
    X.presentation.geometricCycleClassMap p (asPresentationCycle X p z) = X.geometricCycleClassMap p z := by
  apply (X.presentation.componentBettiEquiv (ModuleCat.of ℚ ℚ) (p + p)).injective
  funext C
  rw [X.presentation.componentBettiEquiv_geometricCycleClassMap]
  unfold asPresentationCycle
  rw [LinearEquiv.apply_symm_apply, X.presentation.componentBettiEquiv_apply]
  let e := integralComponentIso X C
  have H := LinearMap.congr_fun
    (Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety.geometricCycleClassMap_iso_naturality e p)
    ((DimensionCycle.isoLinearEquiv ℚ e p).symm z)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at H
  exact H.symm

private def integralComponent (X : Variety) : irreducibleComponents X.carrier :=
  ⟨Set.univ, by rw [irreducibleComponents_eq_singleton]; exact Set.mem_singleton _⟩

private def fromPresentationCycle (X : Variety) (p : ℕ) (z : X.presentation.RationalDimensionCycle p) :
    RationalDimensionCycle X p :=
  DimensionCycle.isoLinearEquiv ℚ (integralComponentIso X (integralComponent X)) p
    (X.presentation.componentDimensionCycleEquiv p z (integralComponent X))

private theorem fromPresentationCycle_class (X : Variety) (p : ℕ) (z : X.presentation.RationalDimensionCycle p) :
    X.geometricCycleClassMap p (fromPresentationCycle X p z) = X.presentation.geometricCycleClassMap p z := by
  let C := integralComponent X
  let e := integralComponentIso X C
  apply (asIso (Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety.rationalBettiPullback
    e.hom (p + p))).toLinearEquiv.injective
  have H := LinearMap.congr_fun
    (Foundations.Scheme.IntegralProjective.IntegralProjectiveVariety.geometricCycleClassMap_iso_naturality e p)
    (X.presentation.componentDimensionCycleEquiv p z C)
  have Hc := X.presentation.componentBettiEquiv_geometricCycleClassMap p z C
  rw [X.presentation.componentBettiEquiv_apply] at Hc
  exact H.trans Hc.symm

/-- The actual exterior cycle product on the chosen integral projective
product. Presentation cycles are transported through their unique integral
components before and after the upstream geometric exterior product. -/
def nativeExteriorCycle {X Y P : Variety} (f : P.toOver ⟶ X.toOver) (g : P.toOver ⟶ Y.toOver)
    (h : IsLimit (BinaryFan.mk f g)) (c d : ℕ)
    (z : RationalDimensionCycle X c) (w : RationalDimensionCycle Y d) : RationalDimensionCycle P (c + d) :=
  fromPresentationCycle P (c + d)
    (CycleClass.Thom.IntersectionGeometry.exteriorCycleProduct X.presentation Y.presentation P.presentation f g h c d
      (asPresentationCycle X c z) (asPresentationCycle Y d w))

/-- On actual rational Betti groups this exterior cycle gives the exterior
cup of the two native cycle classes, with equality of degrees explicit. -/
theorem nativeExteriorCycle_class {X Y P : Variety} (f : P.toOver ⟶ X.toOver) (g : P.toOver ⟶ Y.toOver)
    (h : IsLimit (BinaryFan.mk f g)) (c d : ℕ)
    (z : RationalDimensionCycle X c) (w : RationalDimensionCycle Y d) :
    P.rationalCycleClass (c + d) (nativeExteriorCycle f g h c d z w) =
      degreeCast P (add_add_add_comm c c d d)
        (externalCup (Mumford.Betti.pointsMap f) (Mumford.Betti.pointsMap g) (c + c) (d + d)
          (X.rationalCycleClass c z ⊗ₜ[ℚ] Y.rationalCycleClass d w)) := by
  simp only [CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric]
  rw [nativeExteriorCycle, fromPresentationCycle_class, CycleClass.Thom.Exterior.cycle_class_exterior,
    asPresentationCycle_class, asPresentationCycle_class, externalCup_tmul, degreeCast_apply]
  rfl

#print axioms nativeProduct_dim
#print axioms nativeExteriorCycle_class

end

end Mumford.GeometricCorrespondences
