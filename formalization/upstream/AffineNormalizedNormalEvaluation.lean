import MumfordUpstream.AffineChartNormalCoordinates

/-! Evaluation of algebraic forms in the holomorphic chart in which
the actual defining equation is the normal coordinate. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.Analysis.DifferentialForms.Manifold
open OAI.Geometry.ComplexTorus.RiemannProjectivity
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {A : Type} [CommRing A] [Algebra ℂ A]
variable {N : Type} [NormedAddCommGroup N] [NormedSpace ℂ N] [FiniteDimensional ℂ N]

private abbrev Point := AffineComplexPoints.affineComplexPoints A

variable {n : ℕ} (e : OpenPartialHomeomorph (Point (A := A)) (Fin n → ℂ))
  (he : e ∈ OAI.AlgebraicGeometry.ComplexPoints.Analytic.SmoothSchemeManifold.affineRegularAtlas A n)
  (q : OpenPartialHomeomorph (Fin n → ℂ) (N × ℂ))
  (hS : q.source ⊆ e.target) (hQ : DifferentiableOn ℂ q.symm q.target)

private abbrev W := ChartEquiv.chartTargetOpen q

include he hS hQ in
theorem normalizedNormalEvaluation_contMDiff (a : A) :
    ContMDiff 𝓘(ℂ,N × ℂ) 𝓘(ℂ) ∞ (fun z : W q => e.symm (q.symm z) a) := by
  have ha : DifferentiableOn ℂ (fun y => e.symm y a) e.target := (he.1 a).differentiableOn (by simp)
  have hd : DifferentiableOn ℂ (fun z => e.symm (q.symm z) a) q.target :=
    ha.comp hQ (fun _ hz => hS (q.map_target hz))
  have hs := HolomorphicContourF.Constructions.HolomorphicDerivative.contDiffOn_infty_of_differentiableOn q.open_target hd
  intro z
  apply (contMDiffAt_subtype_iff (U := W q) (x := z)
    (f := fun y : N × ℂ => e.symm (q.symm y) a)).mpr
  exact (hs.contDiffAt (q.open_target.mem_nhds z.property)).contMDiffAt

/-- The evaluation map of the actual algebraic coordinate ring, transported
to the genuine normalized product chart. -/
def normalizedNormalEvaluation : A →ₐ[ℂ] C(W q,ℂ) where
  toFun a := ⟨fun z => e.symm (q.symm z) a, (normalizedNormalEvaluation_contMDiff e he q hS hQ a).continuous⟩
  map_zero' := by ext z; exact map_zero (e.symm (q.symm z))
  map_one' := by ext z; exact map_one (e.symm (q.symm z))
  map_add' a b := by ext z; exact map_add (e.symm (q.symm z)) a b
  map_mul' a b := by ext z; exact map_mul (e.symm (q.symm z)) a b
  commutes' c := by ext z; exact (e.symm (q.symm z)).commutes c

theorem normalizedNormalEvaluation_equation (g : A)
    (hG : ∀ v, (q v).2 = e.symm v g) (z : W q) :
    normalizedNormalEvaluation e he q hS hQ g z = z.val.2 := by
  change e.symm (q.symm z) g = z.val.2
  rw [← hG, q.right_inv z.property]

#print axioms normalizedNormalEvaluation_contMDiff
#print axioms normalizedNormalEvaluation_equation

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
