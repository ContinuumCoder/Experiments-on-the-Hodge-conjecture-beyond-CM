import MumfordUpstream.CubicWitnessClosedCenter
import MumfordUpstream.CubicCompactPivotChart
import MumfordUpstream.CubicAlgebraicAnalyticEquations

/-! The actual closed cubic is a hypersurface in each affine chart of
the smooth projective-bundle ambient scheme. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization
open CubicAlgebraicAmbient CubicAlgebraicDivisorGlobal CubicAlgebraicDivisorCharts
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open CubicCompactPivotChart
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private abbrev A := witnessCoefficients

theorem witnessPivotEquation_regular (b : Bool) (p : Fin 5) :
    IsRegular (pivotEquation A b p) := by
  apply isRegular_iff_ne_zero.mpr
  intro h
  let F := cubicChartForm A b
  apply cubicChartFraction_ne_zero F (cubicChartForm_ne_zero A b) p
  apply (SpaceChart.MvPolynomial.chartRingEquiv chartBase p).injective
  rw [map_zero]
  change SpaceChart.MvPolynomial.dehomogenizeAt chartBase p (Away.mk _ _ 3 F _) = _
  rw [SpaceChart.MvPolynomial.dehomogenizeAt_mk]
  exact h

/-- At every point of the ambient scheme the actual compact cubic
pulls back to the principal quotient by a nonzerodivisor. -/
theorem witnessCompactCubic_affine_hypersurface_chart (x : cubicAmbientScheme) :
    ∃ (b : Bool) (p : Fin 5),
      x ∈ (ambientPivotChart b p).opensRange ∧ IsRegular (pivotEquation A b p) ∧
        IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {pivotEquation A b p}))))
          (divisorPivotChart A b p) (ambientPivotChart b p) (cubicDivisorToAmbient A) := by
  obtain ⟨b,y,rfl⟩ := witnessAmbientBaseCover.exists_eq x
  have hCover := TopologicalSpace.IsOpenCover.mk
    (MvPolynomialClosure.MvPolynomial.iSup_coordinateOpen_eq_top (R := chartBase) (σ := Fin 5))
  obtain ⟨p,hp⟩ := hCover.exists_mem y
  refine ⟨b,p,?_,witnessPivotEquation_regular b p,divisorPivotChart_isPullback A b p⟩
  have h : (ambientPivotChart b p).opensRange = chartImmersion b ''ᵁ
      MvPolynomialClosure.MvPolynomial.coordinateOpen (R := chartBase) p := by
    unfold ambientPivotChart
    rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_comp, Proj.opensRange_awayι]
  rw [h]
  exact ⟨y,hp,rfl⟩

#print axioms witnessCompactCubic_affine_hypersurface_chart

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
