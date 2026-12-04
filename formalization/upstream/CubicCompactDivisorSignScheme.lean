import MumfordUpstream.CubicCompactAmbientSignScheme
import MumfordUpstream.CubicAlgebraicCoverScale

/-! The covering sign preserves the actual algebraic cubic divisor
scheme-theoretically on the compact model. -/

namespace MumfordUpstream.CubicAlgebraicAmbient

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open CubicProjectiveBaseTransition CubicAlgebraicDivisorCharts CubicAlgebraicDivisorOverlap
open CubicAlgebraicDivisorGlobal CubicAlgebraicCoverScale CubicAlgebraicEquations
open Mumford.CubicDivisorTransition

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private abbrev d := signScales chartBase
private abbrev g := coordinateScaleGraded d
private abbrev i : ℂ →+* MvPolynomial (Fin 5) chartBase := MvPolynomial.C.comp Polynomial.C

private theorem cubicChartForm_sign (A : CubicCoefficients ℂ) (b : Bool) :
    g (cubicChartForm A b : MvPolynomial (Fin 5) chartBase) =
      MvPolynomial.C (↑(1 : chartBaseˣ) : chartBase) * (cubicChartForm A b).val := by
  have hc : (A.map i).map g.toRingHom = A.map i := by
    simp [CubicCoefficients.map, LinearCoefficients.map, i]
  have h0 : g (X 0) = X 0 := by simp [g, signScales]
  have h1 : g (X 1) = X 1 := by simp [g, signScales]
  have h2 : g (X 2) = X 2 := by simp [g, signScales]
  have h3 : g (X 3) = X 3 := by simp [g, signScales]
  have h4 : g (X 4) = -X 4 := by simp [g, signScales]
  cases b
  · change g (finiteEquation (A.map i) (C Polynomial.X) (X 0) (X 1) (X 2) (X 3) (X 4)) =
      C (1 : chartBase) * finiteEquation (A.map i) (C Polynomial.X) (X 0) (X 1) (X 2) (X 3) (X 4)
    have h := map_finiteEquation g.toRingHom (A.map i) (C Polynomial.X) (X 0) (X 1) (X 2) (X 3) (X 4)
    exact h.trans (by
      change finiteEquation ((A.map i).map g.toRingHom) (g (C Polynomial.X))
          (g (X 0)) (g (X 1)) (g (X 2)) (g (X 3)) (g (X 4)) = _
      rw [hc]
      simp only [coordinateScaleGraded_C, h0, h1, h2, h3, h4, map_one, one_mul, finiteEquation, neg_sq])
  · change g (infinityEquation (A.map i) (C Polynomial.X) (X 0) (X 1) (X 2) (X 3) (X 4)) =
      C (1 : chartBase) * infinityEquation (A.map i) (C Polynomial.X) (X 0) (X 1) (X 2) (X 3) (X 4)
    have h := map_infinityEquation g.toRingHom (A.map i) (C Polynomial.X) (X 0) (X 1) (X 2) (X 3) (X 4)
    exact h.trans (by
      change infinityEquation ((A.map i).map g.toRingHom) (g (C Polynomial.X))
          (g (X 0)) (g (X 1)) (g (X 2)) (g (X 3)) (g (X 4)) = _
      rw [hc]
      simp only [coordinateScaleGraded_C, h0, h1, h2, h3, h4, map_one, one_mul, infinityEquation, neg_sq])

variable (A : CubicCoefficients ℂ)

private def divisorChartSign (b : Bool) : chartDivisorScheme A b ⟶ chartDivisorScheme A b :=
  (cubicChartScaleIso (cubicChartForm A b) (cubicChartForm A b) d 1 (cubicChartForm_sign A b)).hom

private theorem divisorChartSign_inclusion (b : Bool) :
    divisorChartSign A b ≫ chartDivisorInclusion A b =
      chartDivisorInclusion A b ≫ chartSign chartBase :=
  cubicChartScaleIso_hom_immersion _ _ _ _ _

private def signCoconeChart (b : Bool) : chartDivisorScheme A b ⟶ cubicDivisorScheme A :=
  divisorChartSign A b ≫ divisorChartImmersion A b

private theorem signCoconeChart_over (b : Bool) :
    signCoconeChart A b ≫ cubicDivisorToAmbient A =
      (divisorChartImmersion A b ≫ cubicDivisorToAmbient A) ≫ cubicAmbientSign := by
  unfold signCoconeChart
  rw [Category.assoc, divisorChart_comm, ← Category.assoc, divisorChartSign_inclusion,
    Category.assoc, Category.assoc, cubicAmbientSign_chart]

private def divisorSignCocone : Cocone (divisorDiagram A) :=
  WidePushoutShape.mkCocone (divisorOverlapToChart A false ≫ signCoconeChart A false)
    (signCoconeChart A) (fun b => by
      apply (cancel_mono (cubicDivisorToAmbient A)).mp
      change (divisorOverlapToChart A b ≫ signCoconeChart A b) ≫ cubicDivisorToAmbient A =
        (divisorOverlapToChart A false ≫ signCoconeChart A false) ≫ cubicDivisorToAmbient A
      have h (j : Bool) : divisorOverlapToChart A j ≫ divisorChartImmersion A j =
          divisorOverlapImmersion A := colimit.w (divisorDiagram A) (WidePushoutShape.Hom.init j)
      have he (j : Bool) : (divisorOverlapToChart A j ≫ signCoconeChart A j) ≫ cubicDivisorToAmbient A =
          (divisorOverlapImmersion A ≫ cubicDivisorToAmbient A) ≫ cubicAmbientSign := by
        rw [Category.assoc, signCoconeChart_over, ← Category.assoc,
          ← Category.assoc (divisorOverlapToChart A j), h]
      exact (he b).trans (he false).symm)

def cubicDivisorSign : cubicDivisorScheme A ⟶ cubicDivisorScheme A :=
  colimit.desc (divisorDiagram A) (divisorSignCocone A)

theorem cubicDivisorSign_inclusion :
    cubicDivisorSign A ≫ cubicDivisorToAmbient A = cubicDivisorToAmbient A ≫ cubicAmbientSign := by
  have h (b : Bool) : divisorChartImmersion A b ≫ cubicDivisorSign A ≫ cubicDivisorToAmbient A =
      divisorChartImmersion A b ≫ cubicDivisorToAmbient A ≫ cubicAmbientSign := by
    rw [← Category.assoc, show divisorChartImmersion A b ≫ cubicDivisorSign A = signCoconeChart A b
      from colimit.ι_desc (divisorSignCocone A) (some b), signCoconeChart_over, Category.assoc]
  apply colimit.hom_ext
  intro j
  cases j with
  | none =>
    have he : divisorOverlapToChart A false ≫ divisorChartImmersion A false =
        colimit.ι (divisorDiagram A) none :=
      colimit.w (divisorDiagram A) (WidePushoutShape.Hom.init false)
    rw [← he, Category.assoc, h, ← Category.assoc]
  | some b => exact h b

theorem cubicDivisorSign_sq : cubicDivisorSign A ≫ cubicDivisorSign A = 𝟙 _ := by
  apply (cancel_mono (cubicDivisorToAmbient A)).mp
  rw [Category.assoc, cubicDivisorSign_inclusion, ← Category.assoc, cubicDivisorSign_inclusion,
    Category.assoc, cubicAmbientSign_sq, Category.comp_id, Category.id_comp]

#print axioms cubicDivisorSign_inclusion

end

end MumfordUpstream.CubicAlgebraicAmbient
