import MumfordUpstream.AffinePrincipalNormalChartBasis
import MumfordUpstream.ComplexNormalChartStalk
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-! The literal affine defining equation supplies the normal map
of the actual supported-cohomology chart at a divisor point. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.NormalPairRecenter
open OAI.AlgebraicGeometry.Foundations.Scheme
open scoped ContDiff Manifold Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1750000

variable (A : Type) [CommRing A] [Algebra ℂ A] (g : A)

private abbrev X := AffineComplexPoints.affineSchemeOver ℂ A
private abbrev Z := AffineComplexPoints.affineSchemeOver ℂ (Mumford.Cubic.hypersurfaceRing g)
private abbrev i := schemeComplexPoints.map (affinePrincipalDivisorMap A g)

variable {N : Type} [NormedAddCommGroup N] [NormedSpace ℂ N]
  (Q : OpenPartialHomeomorph (schemeComplexPoints (X A)) (N × ℂ))
  (x : schemeComplexPoints (Z A g)) (hx : i A g x ∈ Q.source)
  (hEquation : ∀ y ∈ Q.source, (Q y).2 = RegularFunctions.globalEvaluation y (affineTopEquation A g))

private def normalChartHorizontalTranslation : N × ℂ ≃ₜ N × ℂ :=
  (Homeomorph.addRight (-(Q (i A g x)).1)).prodCongr (Homeomorph.refl ℂ)

private abbrev q := Q.transHomeomorph (normalChartHorizontalTranslation A g Q x)

theorem centeredAffinePrincipalChart_normal (y : schemeComplexPoints (X A)) :
    (q A g Q x y).2 = (Q y).2 := rfl

include hx hEquation in
theorem exists_affinePrincipalImmersionNormalPair :
    ∃ P : ImmersionNormalPair N ℂ (i A g) x,
      P.ambientChart = q A g Q x ∧
      ∀ y : P.neighborhood, P.normalCoordinate y =
        RegularFunctions.globalEvaluation y.val (affineTopEquation A g) := by
  let e := q A g Q x
  have hX₀ : (Q (i A g x)).2 = 0 := (hEquation _ hx).trans
    ((affinePrincipalDivisorPoint_mem_range_iff A g (i A g x)).mp ⟨x,rfl⟩)
  have hX : e (i A g x) = (0,0) :=
    Prod.ext (add_neg_cancel ((Q (i A g x)).1)) hX₀
  have hx' : i A g x ∈ e.source := hx
  have h₀ : (0 : N × ℂ) ∈ e.target :=
    show ((0 : N),(0 : ℂ)) ∈ e.target from hX ▸ e.map_source hx'
  obtain ⟨r,hr,hB₀⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds h₀)
  have hB : Metric.ball (0 : N) r ×ˢ Metric.ball (0 : ℂ) r ⊆ e.target := by
    rw [ball_prod_same]
    exact hB₀
  let P : ImmersionNormalPair N ℂ (i A g) x :=
    { radius := r
      radius_pos := hr
      ambientChart := e
      product_subset_target := hB
      point_mem_source := hx'
      point_coordinates := hX
      range_iff := by
        rintro _ ⟨z,hz,rfl⟩
        have hz' : e.symm z ∈ Q.source := e.map_target (hB hz)
        exact (affinePrincipalDivisorPoint_mem_range_iff A g (e.symm z)).trans
          ((congrArg (· = 0) (hEquation _ hz')).to_iff).symm }
  refine ⟨P,rfl,?_⟩
  intro y
  change (Q y.val).2 = _
  exact hEquation _ (P.neighborhood_subset_source y.property)

#print axioms exists_affinePrincipalImmersionNormalPair

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
