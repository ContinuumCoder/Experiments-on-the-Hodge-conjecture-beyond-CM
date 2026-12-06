import MumfordUpstream.NativeProjectiveProduct
import MumfordUpstream.ExternalCupKoszul
import MumfordUpstream.GeometricCorrespondences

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
