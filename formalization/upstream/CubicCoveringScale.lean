import MumfordUpstream.CubicAlgebraicDivisorGlobal

/-! Multiplying the covering coordinate by a unit is compatible with the
homogeneous equations of both projective charts of the compact cubic. -/

namespace MumfordUpstream.CubicCoveringScale

open AlgebraicGeometry CategoryTheory Graded HomogeneousIdeal MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicDivisorCharts CubicAlgebraicEquations
open CubicAlgebraicDivisorGlobal CubicAlgebraicDivisorOverlap CubicProjectiveBaseTransition
open Mumford.CubicDivisorTransition
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- Multiply the radicand on the two charts by the same scalar. -/
def twist {R : Type*} [CommRing R] (A : CubicCoefficients R) (c : R) : CubicCoefficients R :=
  { A with lambda := c * A.lambda, a5 := c * A.a5, a5Base := c * A.a5Base }

theorem finiteEquation_twist {R : Type*} [CommRing R] (A : CubicCoefficients R) (r h e b f x z : R) :
    finiteEquation (twist A (r^2)) h e b f x (r*z) = r^2 * finiteEquation A h e b f x z := by
  simp only [twist, finiteEquation]
  ring

theorem infinityEquation_twist {R : Type*} [CommRing R] (A : CubicCoefficients R) (r k e b f x z : R) :
    infinityEquation (twist A (r^2)) k e b f x (r*z) = r^2 * infinityEquation A k e b f x z := by
  simp only [twist, infinityEquation]
  ring

private abbrev G := gradedCoordinates chartBase
private abbrev R := MvPolynomial (Fin 5) chartBase
private abbrev c : ℂ →+* R := MvPolynomial.C.comp Polynomial.C

private def coveringScale (r : ℂˣ) (j : Fin 5) : chartBaseˣ :=
  if j = 4 then Units.map (Polynomial.C : ℂ →+* chartBase) r else 1

private abbrev scale (r : ℂˣ) := coordinateScaleGraded (coveringScale r)

private theorem scaleChartForm (A : CubicCoefficients ℂ) (r : ℂˣ) (b : Bool) :
    scale r (cubicChartForm (twist A ((r : ℂ)^2)) b : R) =
      c ((r : ℂ)^2) * (cubicChartForm A b : R) := by
  let f := (scale r).toRingHom
  have hC (a : chartBase) : f (MvPolynomial.C a) = MvPolynomial.C a := coordinateScaleGraded_C _ _
  have hA (a : ℂ) : ((twist A a).map c).map f = twist (A.map c) (c a) := by
    simp [CubicCoefficients.map, LinearCoefficients.map, twist, hC]
  have hX (i : Fin 5) : f (MvPolynomial.X i) = if i = 4 then c (r : ℂ) * MvPolynomial.X i else MvPolynomial.X i := by
    change scale r (MvPolynomial.X i) = _
    simp only [coordinateScaleGraded_X, coveringScale]
    split_ifs <;> simp [c]
  have ht : f (MvPolynomial.C Polynomial.X) = MvPolynomial.C Polynomial.X :=
    coordinateScaleGraded_C _ _
  have h₀ := hX 0
  have h₁ := hX 1
  have h₂ := hX 2
  have h₃ := hX 3
  have h₄ := hX 4
  simp only [Fin.reduceEq, ↓reduceIte] at h₀ h₁ h₂ h₃ h₄
  cases b
  · change f (finiteEquation ((twist A ((r : ℂ)^2)).map c) (MvPolynomial.C Polynomial.X)
      (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) (MvPolynomial.X 4)) = _
    rw [map_finiteEquation, hA, ht, h₀, h₁, h₂, h₃, h₄, map_pow,
      finiteEquation_twist]
    rfl
  · change f (infinityEquation ((twist A ((r : ℂ)^2)).map c) (MvPolynomial.C Polynomial.X)
      (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) (MvPolynomial.X 4)) = _
    rw [map_infinityEquation, hA, ht, h₀, h₁, h₂, h₃, h₄, map_pow,
      infinityEquation_twist]
    rfl

private abbrev chartForm (A : CubicCoefficients ℂ) (r : ℂˣ) (b : Bool) :=
  cubicChartForm (twist A ((r : ℂ)^2)) b

private theorem scale_mem (A : CubicCoefficients ℂ) (r : ℂˣ) (b : Bool) :
    (cubicIdeal (chartForm A r b)).toIdeal ≤
      (cubicIdeal (cubicChartForm A b)).toIdeal.comap (scale r).toRingHom := by
  change Ideal.span {(chartForm A r b : R)} ≤ _
  rw [Ideal.span_singleton_le_iff_mem]
  change scale r (chartForm A r b : R) ∈ (cubicIdeal (cubicChartForm A b)).toIdeal
  rw [scaleChartForm]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))

private abbrev quotient (F : G 3) := GradedQuotient.HomogeneousIdeal.quotientGrading (cubicIdeal F)
private abbrev q (F : G 3) := GradedQuotient.HomogeneousIdeal.quotientGradingHom (cubicIdeal F)

private def scaleQuotient (A : CubicCoefficients ℂ) (r : ℂˣ) (b : Bool) :
    quotient (chartForm A r b) →+*ᵍ quotient (cubicChartForm A b) :=
  GradedQuotient.HomogeneousIdeal.quotientGradingMap (scale r) _ _ (scale_mem A r b)

private theorem scaleQuotient_comp (A : CubicCoefficients ℂ) (r : ℂˣ) (b : Bool) :
    (scaleQuotient A r b).comp (q (chartForm A r b)) = (q (cubicChartForm A b)).comp (scale r) := by
  apply DFunLike.ext
  intro p
  exact GradedQuotient.HomogeneousIdeal.quotientGradingMap_mk (scale r)
    (cubicIdeal (chartForm A r b)) (cubicIdeal (cubicChartForm A b)) (scale_mem A r b) p

private theorem q_irrelevant_le (F : G 3) : (irrelevant G).map (q F) ≤ irrelevant (quotient F) := by
  apply HomogeneousIdeal.map_le_of_le_comap
  intro a ha
  change q F a ∈ irrelevant (quotient F)
  rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply] at ha ⊢
  rw [← (q F).map_directSumDecompose, ha, map_zero]

private theorem scaleQuotient_irrelevant_le (A : CubicCoefficients ℂ) (r : ℂˣ) (b : Bool) :
    irrelevant (quotient (cubicChartForm A b)) ≤
      (irrelevant (quotient (chartForm A r b))).map (scaleQuotient A r b) := by
  calc
    _ ≤ (irrelevant G).map (q (cubicChartForm A b)) :=
      GradedQuotient.HomogeneousIdeal.quotientGradingHom_irrelevant_le _
    _ ≤ ((irrelevant G).map (scale r)).map (q (cubicChartForm A b)) :=
      HomogeneousIdeal.map_mono _ (coordinateScale_irrelevant_le _)
    _ = (irrelevant G).map ((q (cubicChartForm A b)).comp (scale r)) :=
      HomogeneousIdeal.map_map _ _
    _ = (irrelevant G).map ((scaleQuotient A r b).comp (q (chartForm A r b))) :=
      congrArg ((irrelevant G).map ·) (scaleQuotient_comp A r b).symm
    _ = ((irrelevant G).map (q (chartForm A r b))).map (scaleQuotient A r b) :=
      (HomogeneousIdeal.map_map _ _).symm
    _ ≤ _ := HomogeneousIdeal.map_mono _ (q_irrelevant_le _)

/-- Multiplication by the square root on the covering coordinate is a
morphism of the actual projective chart divisors. -/
def coveringScaleChart (A : CubicCoefficients ℂ) (r : ℂˣ) (b : Bool) :
    chartDivisorScheme A b ⟶ chartDivisorScheme (twist A ((r : ℂ)^2)) b :=
  Proj.map (scaleQuotient A r b) (scaleQuotient_irrelevant_le A r b)

@[reassoc]
theorem coveringScaleChart_inclusion (A : CubicCoefficients ℂ) (r : ℂˣ) (b : Bool) :
    coveringScaleChart A r b ≫ chartDivisorInclusion (twist A ((r : ℂ)^2)) b =
      chartDivisorInclusion A b ≫ (projectiveDiagonalIso (coveringScale r)).hom := by
  change Proj.map (scaleQuotient A r b) _ ≫ Proj.map (q (chartForm A r b)) _ =
    Proj.map (q (cubicChartForm A b)) _ ≫ Proj.map (scale r) _
  rw [← Proj.map_comp, ← Proj.map_comp]
  congr 1

#print axioms scaleChartForm
#print axioms coveringScaleChart_inclusion

end

end MumfordUpstream.CubicCoveringScale
