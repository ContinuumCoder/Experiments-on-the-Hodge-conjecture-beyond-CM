import MumfordUpstream.CubicAlgebraicInteriorCohomology
import MumfordUpstream.CubicMovingRegularSign
import MumfordUpstream.CubicRegularIHBettiSign

/-! Equivariance of the canonical middle intersection restriction
on the literal complex points of the algebraic regular open. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Set
open Mumford.CubicPlaneConfiguration
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

private abbrev Q := ModuleCat.of ℚ ℚ

variable (q : CubicPlaneParameter) (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) =
  range (movingSectionAmbientPoint q.rows q.2))

private abbrev U := cubicFamilyRegularTop q
private abbrev T := schemeComplexPointsFunctor.obj (movingCubicRegularOver q hJ)
private abbrev E : U q ≅ T q hJ := TopCat.isoOfHomeo (movingCubicRegularPointHomeomorph q hJ)
private abbrev u : U q ≅ U q := TopCat.isoOfHomeo (cubicFamilyOpenInvolution q)
private abbrev σ : T q hJ ≅ T q hJ := TopCat.isoOfHomeo (movingCubicRegularSignHomeomorph q hJ)

theorem movingCubicRegularSignHomeomorph_involutive :
    Function.Involutive (movingCubicRegularSignHomeomorph q hJ) := by
  let d := movingCubicRegularPointHomeomorph q hJ
  let r := cubicFamilyOpenInvolution q
  have h (x : cubicFamilyOpen q) : r (r x) = x :=
    Subtype.ext (Subtype.ext (ambientSignHomeomorphism.left_inv x.val.val))
  intro x
  change d (r (d.symm (d (r (d.symm x))))) = x
  rw [d.symm_apply_apply, h, d.apply_symm_apply]

private theorem movingRegularAlgebraicSign_square : (σ q hJ).inv ≫ (E q hJ).inv = (E q hJ).inv ≫ (u q).inv := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  let h := movingCubicRegularPointHomeomorph q hJ
  let s := (cubicFamilyOpenInvolution q).symm
  change h.symm (h (s (h.symm x))) = s (h.symm x)
  exact h.symm_apply_apply _

theorem cubicIH4ToAlgebraicRegularBetti_sign (a : cubicFamilyIntersectionCohomology q 4) :
    cubicIH4ToAlgebraicRegularBetti q hJ (cubicFamilyIH4Sign q a) =
      Functor.singularCohomologyPullback Q (σ q hJ).hom 4 (cubicIH4ToAlgebraicRegularBetti q hJ a) := by
  let r := cubicFamilyIH4ToRegularBetti q hJ
  let p := Functor.singularCohomologyPullback Q (E q hJ).inv 4
  let s := Functor.singularCohomologyPullback Q (u q).inv 4
  let v := Functor.singularCohomologyPullback Q (σ q hJ).inv 4
  have h : s ≫ p = p ≫ v := by
    rw [show s = _ from rfl, show p = _ from rfl, show v = _ from rfl,
      ← Functor.singularCohomologyPullback_comp, ← Functor.singularCohomologyPullback_comp,
      movingRegularAlgebraicSign_square]
  have h' : (σ q hJ).hom = (σ q hJ).inv := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    let e := movingCubicRegularSignHomeomorph q hJ
    change e x = e.symm x
    apply e.injective
    exact (movingCubicRegularSignHomeomorph_involutive q hJ x).trans (e.apply_symm_apply x).symm
  change p (r (cubicFamilyIH4Sign q a)) = Functor.singularCohomologyPullback Q (σ q hJ).hom 4 (p (r a))
  rw [cubicFamilyIH4ToRegularBetti_sign, h']
  exact ConcreteCategory.congr_hom h (r a)

#print axioms cubicIH4ToAlgebraicRegularBetti_sign

end
end MumfordUpstream.CubicAmbientTopology
