import OAI.AlgebraicTopology.Kunneth.ManifoldComparisonCochain
import OAI.Analysis.DifferentialForms.Manifold.ClosedPullback

/-! The exterior-product comparison on actual smooth singular
cochains, allowing a tangential form with nonzero derivative.
The closed second factor can be the normalized meridian form. -/

namespace MumfordUpstream.LogarithmicMeridian

open CategoryTheory Opposite Set
open OAI.AlgebraicTopology
open OAI.AlgebraicTopology.Kunneth
open OAI.AlgebraicTopology.Kunneth.ManifoldComparisonCochain.Constructions
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold Simplicial
open scoped OAI.Geometry.Foundations.ConvexStdSimplexMetric.Convexity.StdSimplex

noncomputable section

set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

/-- In degree zero the exterior-product comparison is given by the
homotopy applied to the derivative of the first factor. -/
theorem manifoldIntegrationDifference_eq_homotopy_derivative_zero {q : ℕ}
    (a : Algebra.SmoothManifoldForm E X 0) (b : ManifoldDeRham.manifoldClosedForms E X q) :
    manifoldIntegrationDifference a b =
      manifoldComparisonCochain (Algebra.SmoothManifoldForm.d a) b := by
  apply Products.Cup.cochain_ext (Cohomology.Singular.ManifoldSmooth.manifoldSmoothSingularSubcomplex
    E X).toSSet (ModuleCat.of ℂ ℂ)
  intro σ
  rw [manifoldIntegrationDifference_evaluation,manifoldComparisonCochain_evaluation,
    ← ManifoldWedgeRestriction.Constructions.simplexManifoldTensorRestriction_d]
  exact (SimplexComparisonHomotopy.Constructions.simplexComparisonHomotopy_zero q _).symm

/-- Integration of the exterior product with a fixed closed form is
chain homotopic to the corresponding cup product. This version retains
the homotopy applied to the derivative, for overlap forms that need
not be closed separately. -/
theorem manifoldIntegrationDifference_eq_homotopy_derivative {p q : ℕ}
    (a : Algebra.SmoothManifoldForm E X (p + 1))
    (b : ManifoldDeRham.manifoldClosedForms E X q) :
    manifoldIntegrationDifference a b =
      (Cohomology.Singular.ManifoldSmooth.manifoldSmoothCochains E (ModuleCat.of ℂ ℂ) X).d
        (q + p) (q + p + 1) (manifoldComparisonCochain a b) +
      manifoldComparisonCochain (Algebra.SmoothManifoldForm.d a) b := by
  apply Products.Cup.cochain_ext (Cohomology.Singular.ManifoldSmooth.manifoldSmoothSingularSubcomplex
    E X).toSSet (ModuleCat.of ℂ ℂ)
  intro σ
  rw [manifoldIntegrationDifference_evaluation,map_add]
  erw [manifoldComparisonCochain_d_evaluation (p := p) (q := q) a b σ]
  rw [manifoldComparisonCochain_evaluation,
    ← ManifoldWedgeRestriction.Constructions.simplexManifoldTensorRestriction_d]
  have h := SimplexComparisonHomotopy.Constructions.simplexComparisonHomotopy_succ q p
    (ManifoldWedgeRestriction.Constructions.simplexManifoldTensorRestriction σ a b)
  exact ((eq_sub_iff_add_eq.mp h).symm).trans (add_comm _ _)

#print axioms manifoldIntegrationDifference_eq_homotopy_derivative_zero
#print axioms manifoldIntegrationDifference_eq_homotopy_derivative

private theorem simplexManifoldFormRestriction_composition {F Y : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,F) ∞ Y] {n k : ℕ}
    (f : X → Y) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (σ : (Cohomology.Singular.ManifoldSmooth.manifoldSmoothSingularSubcomplex E X).toSSet _⦋n⦌)
    (τ : (Cohomology.Singular.ManifoldSmooth.manifoldSmoothSingularSubcomplex F Y).toSSet _⦋n⦌)
    (h : ∀ z : Convexity.StdSimplex ℝ (Fin (n+1)),
      (TopCat.of Y).toSSetObjEquiv (op ⦋n⦌) τ.val z =
        f ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) σ.val z))
    (a : Algebra.SmoothManifoldForm F Y k) :
    SimplexFormPullback.Constructions.simplexManifoldFormRestriction σ k
      (Algebra.SmoothManifoldForm.pullback f hf a) =
    SimplexFormPullback.Constructions.simplexManifoldFormRestriction τ k a := by
  let S := SimplexFormDomain.Constructions.coordinateSimplex n
  let s := SimplexFormExtension.Constructions.globalSimplexParameter σ
  let t := SimplexFormExtension.Constructions.globalSimplexParameter τ
  have hs := SimplexFormExtension.Constructions.globalSimplexParameter_smooth σ
  have ht := SimplexFormExtension.Constructions.globalSimplexParameter_smooth τ
  have hEq : Set.EqOn (f ∘ s) t S := by
    intro z hz
    change f (s z) = t z
    rw [show s z = _ from SimplexFormExtension.Constructions.globalSimplexParameter_apply σ z hz,
      show t z = _ from SimplexFormExtension.Constructions.globalSimplexParameter_apply τ z hz]
    exact (h _).symm
  calc
    _ = SimplexFormPullback.Constructions.restrictedManifoldPullback S (f ∘ s) (hf.comp hs) k a := by
      unfold SimplexFormPullback.Constructions.simplexManifoldFormRestriction
        SimplexFormPullback.Constructions.restrictedManifoldPullback
      simp only [LinearMap.comp_apply,SimplexFormPullback.Constructions.parameterFormPullback_apply]
      rw [Algebra.SmoothManifoldForm.pullback_comp s hs f hf a]
    _ = _ := SimplexFormPullback.Constructions.restrictedManifoldPullback_congr
      (SimplexFormExtension.Constructions.coordinateSimplex_closure_interior n) _ _
        (hf.comp hs) ht hEq a

/-- The same correction cochain restricts to the overlap, by
naturality on actual smooth simplices and their coordinate forms. -/
theorem manifoldComparisonCochain_evaluation_pullback {F Y : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ,F) ∞ Y] {p q : ℕ}
    (f : X → Y) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (σ : (Cohomology.Singular.ManifoldSmooth.manifoldSmoothSingularSubcomplex E X).toSSet _⦋q + p⦌)
    (τ : (Cohomology.Singular.ManifoldSmooth.manifoldSmoothSingularSubcomplex F Y).toSSet _⦋q + p⦌)
    (h : ∀ z : Convexity.StdSimplex ℝ (Fin (q + p + 1)),
      (TopCat.of Y).toSSetObjEquiv (op ⦋q + p⦌) τ.val z =
        f ((TopCat.of X).toSSetObjEquiv (op ⦋q + p⦌) σ.val z))
    (a : Algebra.SmoothManifoldForm F Y (p+1)) (b : ManifoldDeRham.manifoldClosedForms F Y q) :
    Cohomology.Singular.Coefficients.simplicialEvaluation
      (Cohomology.Singular.ManifoldSmooth.manifoldSmoothSingularSubcomplex E X).toSSet
      (ModuleCat.of ℂ ℂ) σ
      (manifoldComparisonCochain (Algebra.SmoothManifoldForm.pullback f hf a)
        (ClosedPullback.manifoldClosedFormsPullback f hf q b)) =
    Cohomology.Singular.Coefficients.simplicialEvaluation
      (Cohomology.Singular.ManifoldSmooth.manifoldSmoothSingularSubcomplex F Y).toSSet
      (ModuleCat.of ℂ ℂ) τ (manifoldComparisonCochain a b) := by
  rw [manifoldComparisonCochain_evaluation,manifoldComparisonCochain_evaluation]
  congr 1
  unfold ManifoldWedgeRestriction.Constructions.simplexManifoldTensorRestriction
  rw [simplexManifoldFormRestriction_composition f hf σ τ h]
  congr 1
  apply Subtype.ext
  exact simplexManifoldFormRestriction_composition f hf σ τ h b.val

#print axioms manifoldComparisonCochain_evaluation_pullback

end
end MumfordUpstream.LogarithmicMeridian
