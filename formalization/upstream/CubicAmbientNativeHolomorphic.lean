import MumfordUpstream.AffineRegularChartSmoothness
import MumfordUpstream.CubicAmbientAlgebraicAtlas
import MumfordUpstream.CubicAmbientPolePullback
import MumfordUpstream.CubicOriginalPivotDoublePole
import MumfordUpstream.CubicWitnessModificationSmooth

/-! The analytic coordinates of the compact cubic ambient manifold agree
holomorphically with its canonical scheme complex points. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory AlgebraicGeometry Filter Set ChartedSpace
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicCompactPivotChart
open CubicWitnessFiniteAffineAmbient
open OAI.AlgebraicGeometry.Comparison.Betti.RegularSmoothness
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.PolynomialEvaluation
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.PolynomialImplicit
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SmoothSchemeManifold
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open MumfordUpstream.AffineRegularChartSmoothness
open scoped Manifold ContDiff Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

private abbrev X := compactAmbientSchemeOver
private abbrev M := AmbientModel

instance compactAmbientSchemeOver_integral : IsIntegral X.left := cubicAmbientScheme_isIntegral

instance compactAmbientSchemeOver_smooth : Smooth X.hom := by
  have h : X.hom = cubicAmbientToComplex := cubicAmbient_structure_eq.symm
  rw [h]
  exact cubicAmbientToComplex_smooth

private def orderCoordinates (p : Fin 5) : (PivotIndex p → ℂ) ≃L[ℂ] M :=
  let j := pivotCoordinateOrder p
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u i => u (j i)
      invFun := fun u i => u (j.symm i)
      left_inv := fun u => funext fun i => congrArg u (j.apply_symm_apply i)
      right_inv := fun u => funext fun i => congrArg u (j.symm_apply_apply i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem orderCoordinates_apply (p : Fin 5) (u : PivotIndex p → ℂ) (j : Fin 5) :
    orderCoordinates p u j = u (pivotCoordinateOrder p j) := rfl

private def e (p : Fin 5) :=
  ((polynomialPointHomeomorph (PivotIndex p)).trans (orderCoordinates p).toHomeomorph).toOpenPartialHomeomorph

private theorem e_regular (p : Fin 5) : e p ∈ affineRegularAtlas (MvPolynomial (PivotIndex p) ℂ) 5 := by
  constructor
  · intro w
    have h := (contDiff_polynomial_eval w ω).comp (orderCoordinates p).symm.contDiff
    exact h.contDiffOn
  · refine ⟨1,fun x _ => map_one x ▸ one_ne_zero,?_⟩
    intro j
    refine ⟨MvPolynomial.X (pivotCoordinateOrder p j),0,?_⟩
    intro x _
    change orderCoordinates p (polynomialPointHomeomorph (PivotIndex p) x) j = _
    simp only [orderCoordinates_apply,polynomialPointHomeomorph_apply,pow_zero,div_one]

private abbrev c (a : AmbientChartIndex) :=
  affineChartOnScheme (CommAlgCat.of ℂ (MvPolynomial (PivotIndex a.2) ℂ)) (ambientPivotAffineOver a.1 a.2) (e a.2)

private def L (p : Fin 5) : M ≃L[ℂ] M :=
  (modelToPatch p).trans ((pivotCoordinatesEquiv p).trans (orderCoordinates p))

private theorem c_symm_apply (a : AmbientChartIndex) (x : M) :
    (c a).symm (L a.2 x) = compactAmbientPointHomeomorph (ambientChartParametrization a x) := by
  rw [affineChartOnScheme_symm_apply]
  have h : (e a.2).symm (L a.2 x) = MvPolynomial.aeval (pivotCoordinatesEquiv a.2 (modelToPatch a.2 x)) := by
    change MvPolynomial.aeval ((orderCoordinates a.2).symm
      (orderCoordinates a.2 (pivotCoordinatesEquiv a.2 (modelToPatch a.2 x)))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [h]
  change schemeComplexPoints.map (ambientPivotAffineOver a.1 a.2)
    (affineSchemePointHomeomorph _ (MvPolynomial.aeval (pivotCoordinatesEquiv a.2 (modelToPatch a.2 x)))) = _
  exact ambientPivotAffineOver_point a.1 a.2 (modelToPatch a.2 x)

private theorem c_target (a : AmbientChartIndex) : (c a).target = univ := rfl

private theorem c_symm_holomorphic (a : AmbientChartIndex) :
    ContMDiff 𝓘(ℂ,M) 𝓘(ℂ,NativeModel X) ω (c a).symm := by
  have h : ContMDiffOn 𝓘(ℂ,M) 𝓘(ℂ,NativeModel X) ω (c a).symm (c a).target :=
    affineChartOnScheme_symm_contMDiffOn (CommAlgCat.of ℂ (MvPolynomial (PivotIndex a.2) ℂ))
      (ambientPivotAffineOver a.1 a.2) (e a.2) (e_regular a.2)
  rwa [c_target,contMDiffOn_univ] at h

/-- The comparison of the compact ambient complex point models is
holomorphic on the actual analytic atlas. -/
theorem compactAmbientPointHomeomorph_contMDiff :
    ContMDiff 𝓘(ℂ,M) 𝓘(ℂ,NativeModel X) ω compactAmbientPointHomeomorph := by
  intro y
  obtain ⟨a,ha⟩ := ambientAnalyticCharts_cover y
  let f := ambientAnalyticChart a
  have hF : f ∈ atlas M CompactAmbient := ⟨a,rfl⟩
  have h₁ : ContMDiffAt 𝓘(ℂ,M) 𝓘(ℂ,M) ω f y :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I := 𝓘(ℂ,M)) (n := ω) hF) ha
  have h₂ : ContMDiff 𝓘(ℂ,M) 𝓘(ℂ,M) ω (L a.2) := (L a.2).contDiff.contMDiff
  have h₃ := c_symm_holomorphic a
  apply ((h₃.comp h₂).contMDiffAt.comp y h₁).congr_of_eventuallyEq
  filter_upwards [f.open_source.mem_nhds ha] with z hz
  change compactAmbientPointHomeomorph z = (c a).symm (L a.2 (f z))
  rw [c_symm_apply,← ambientAnalyticChart_symm_apply a]
  exact congrArg compactAmbientPointHomeomorph (f.left_inv hz).symm

#print axioms compactAmbientPointHomeomorph_contMDiff

end
end MumfordUpstream.CubicAmbientTopology
