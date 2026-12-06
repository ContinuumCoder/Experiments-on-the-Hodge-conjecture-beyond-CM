import OAI.AlgebraicGeometry.ComplexPoints.Analytic.AffineOpenDifferential

/-! Charts lifted through actual affine open immersions are smooth
for the native scheme-point manifold in both directions. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open Set Filter ChartedSpace
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothDomainDimension.Algebraic
open scoped Manifold ContDiff Topology
open CategoryTheory AlgebraicGeometry

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

private abbrev N (X : Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase)
    [IsIntegral X.left] :=
  Fin (OAI.AlgebraicGeometry.Betti.AffineDimension.Realization.functionFieldDifferentialDimension X.hom) → ℂ

variable {X : Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase}
  [IsIntegral X.left] [Smooth X.hom]
  (A : CommAlgCat ℂ) (i : affineSchemeOver ℂ A ⟶ X) [IsOpenImmersion i.left]
  [IsDomain A] [Algebra.Smooth ℂ A]

private abbrev E := Fin (genericDifferentialRank ℂ A) → ℂ

theorem real_liftedAffineChart_contMDiffAt (x : affineComplexPoints A) (r : ℕ∞ω) :
    let c := chartAt (E A) x
    let e := SmoothSchemeManifold.affineChartOnScheme A i c
    let y := schemeComplexPoints.affinePointMap A i x
    ContMDiffAt 𝓘(ℝ,N X) 𝓘(ℝ,E A) r e y ∧
      ContMDiffAt 𝓘(ℝ,E A) 𝓘(ℝ,N X) r e.symm (e y) := by
  let c := chartAt (E A) x
  let e := SmoothSchemeManifold.affineChartOnScheme A i c
  let y := schemeComplexPoints.affinePointMap A i x
  let d := chartAt (N X) y
  have hc : c ∈ SmoothSchemeManifold.affineRegularAtlas A (genericDifferentialRank ℂ A) :=
    chart_mem_atlas _ _
  have hd : d ∈ IntrinsicSmoothSchemeManifold.schemeRegularAtlas X
      (OAI.AlgebraicGeometry.Betti.AffineDimension.Realization.functionFieldDifferentialDimension X.hom) :=
    chart_mem_atlas _ _
  have hx : x ∈ c.source := mem_chart_source _ _
  have hy : y ∈ e.source := ⟨x,hx,rfl⟩
  have hyd : y ∈ d.source := mem_chart_source _ _
  have hyE : e y = c x := SmoothSchemeManifold.affineChartOnScheme_apply A i c x
  let T := d.symm.trans e
  have hT : ContDiffOn ℂ ω T T.source := by
    obtain ⟨V,hV,f,hf,h⟩ := hd
    rw [show T = (SmoothSchemeManifold.affineChartOnScheme
      (schemeComplexPoints.affineOpenAlgebra X V)
      (schemeComplexPoints.affineOpenSchemeMap X V hV) f).symm.trans e by
        change d.symm.trans e = _; rw [h]]
    exact AffineOpenTransitions.contDiffOn_affineOpenChartTransition
      (schemeComplexPoints.affineOpenAlgebra X V) A (schemeComplexPoints.affineOpenSchemeMap X V hV)
        i f c hf hc
  have hTy : d y ∈ T.source := by
    change d y ∈ d.target ∧ d.symm (d y) ∈ e.source
    exact ⟨d.map_source hyd,by rwa [d.left_inv hyd]⟩
  have hLocal : ContMDiffAt 𝓘(ℝ,N X) 𝓘(ℝ,E A) r T (d y) :=
    ((hT.contDiffAt (T.open_source.mem_nhds hTy)).restrict_scalars ℝ).contMDiffAt.of_le le_top
  have hChart : ContMDiffAt 𝓘(ℝ,N X) 𝓘(ℝ,N X) r d y :=
    (contMDiffOn_chart (I := 𝓘(ℝ,N X)) (n := r) (x := y)).contMDiffAt
      (d.open_source.mem_nhds hyd)
  have hEq : e =ᶠ[𝓝 y] T ∘ d := by
    filter_upwards [d.open_source.mem_nhds hyd] with z hz
    change e z = e (d.symm (d z))
    rw [d.left_inv hz]
  refine ⟨(hLocal.comp y hChart).congr_of_eventuallyEq hEq,?_⟩
  rw [hyE]
  have hCi : ContMDiffAt 𝓘(ℝ,E A) 𝓘(ℝ,E A) r c.symm (c x) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ,E A)) (n := r) (x := x)).contMDiffAt
      (c.open_target.mem_nhds (c.map_source hx))
  have hp := (AffineOpenDifferential.real_contMDiff_affinePointMap A i r).contMDiffAt
    (x := c.symm (c x))
  exact hp.comp _ hCi

#print axioms real_liftedAffineChart_contMDiffAt

end
end MumfordUpstream.RelativeBoundaryCoordinates
