import MumfordUpstream.CyclicPeriodNativeIntervalIntersection
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-! Disjoint supports under scalar extension of the compact curve
intersection form. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Set TopologicalSpace Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open scoped TensorProduct

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem bilinForm_baseChange_vanishes {U V W : Type*}
    [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W]
    (K : Type*) [Field K] [Algebra ℚ K]
    (I : LinearMap.BilinForm ℚ V) (i : U →ₗ[ℚ] V) (j : W →ₗ[ℚ] V)
    (h : ∀ x y, I (i x) (j y) = 0)
    (u : K ⊗[ℚ] U) (v : K ⊗[ℚ] W) :
    I.baseChange K (i.baseChange K u) (j.baseChange K v) = 0 := by
  induction u using TensorProduct.inductionOn with
  | add x y hx hy => simp [hx, hy]
  | tmul a x =>
    induction v using TensorProduct.inductionOn with
    | add y z hy hz => rw [map_add, map_add, hy, hz, add_zero]
    | tmul b y => simp [h]

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev V := compactPeriodVariety b p hp
private abbrev X := schemePointSpace (compactPeriodOver b p hp)

/-- The same intersection from evaluation and compact Poincaré duality,
viewed as a bilinear form so that its coefficients can be extended. -/
def compactPeriodCurveIntersectionForm : LinearMap.BilinForm ℚ (compactPeriodRationalH1 b p hp) :=
  (Evaluation.singularEvaluation (ModuleCat.of ℚ ℚ) (X b p hp) 1).comp
    (compactPeriodCurveDuality b p hp).inv.hom

theorem compactPeriodCurveIntersectionForm_apply (x y : compactPeriodRationalH1 b p hp) :
    compactPeriodCurveIntersectionForm b p hp x y = compactPeriodCurveIntersection b p hp x y := rfl

private abbrev H (Y : TopCat) := (Evaluation.singularScalarChains (R := ℚ) Y).homology 1

private abbrev pushOpen (U : Opens ((V b p hp).analyticSpace)) :=
  (singularHomologyPushforward (R := ℚ) (Opens.inclusion' (X := X b p hp) U) 1).hom

/-- Cycles supported in disjoint open sets pair to zero after extending
coefficients to the character field. -/
theorem compactPeriodCurveIntersectionForm_baseChange_disjoint
    (K : Type*) [Field K] [Algebra ℚ K]
    (U W : Opens ((V b p hp).analyticSpace))
    (hUW : Disjoint (U : Set ((V b p hp).analyticSpace)) W)
    (u : K ⊗[ℚ] H (TopCat.of U)) (v : K ⊗[ℚ] H (TopCat.of W)) :
    (compactPeriodCurveIntersectionForm b p hp).baseChange K
      ((pushOpen b p hp U).baseChange K u) ((pushOpen b p hp W).baseChange K v) = 0 := by
  apply bilinForm_baseChange_vanishes
  intro x y
  exact poincareIntersection_eq_zero_of_disjoint_open
    (V b p hp).complexDimension (by rw [compactPeriod_complexDimension]) U W hUW x y

#print axioms compactPeriodCurveIntersectionForm_baseChange_disjoint

end

end MumfordUpstream.CyclicPeriodCompactCurve
