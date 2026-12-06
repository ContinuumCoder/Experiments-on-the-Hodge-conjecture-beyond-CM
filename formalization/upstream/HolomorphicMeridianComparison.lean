import MumfordUpstream.LogarithmicEquationThom
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.HolomorphicPullback
import OAI.AlgebraicGeometry.Comparison.Betti.Open.ManifoldPurity

/-! The logarithmic generator is a closed form of the genuine
holomorphic de Rham complex, and its integration gives the meridian
of the ordinary topological complement. -/

namespace MumfordUpstream.LogarithmicMeridian

open CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev κ := (2 * (Real.pi : ℂ) * Complex.I)

private theorem normalizedLogarithmicForm_pure :
    ManifoldBidegree.HasManifoldBidegree ℂ puncturedPlane 1 0 normalizedLogarithmicForm.val.val := by
  let e := OpenEquivalence.smoothOpenManifoldEquiv puncturedPlane 1
  let a := e.symm normalizedLogarithmicForm.val
  have ha : e a = normalizedLogarithmicForm.val := e.apply_symm_apply _
  rw [← ha]
  apply (Open.ManifoldPurity.Holomorphic.smoothOpenManifoldEquiv_pure_iff (p := 1) (q := 0) a).mpr
  intro x
  have hEval (v : Fin 1 → ℂ) : a x v = κ⁻¹ * x.val⁻¹ * v 0 := by
    let b := OpenEquivalence.openTangentEquiv x
    let w (i : Fin 1) := b.symm (v i)
    have h := normalizedLogarithmicForm_apply x w
    rw [← ha,OpenEquivalence.smoothOpenManifoldEquiv_apply] at h
    have hw : (fun i => b (w i)) = v := by funext i; exact b.apply_symm_apply _
    change a x (fun i => b (w i)) = κ⁻¹ * x.val⁻¹ * b (w 0) at h
    rw [hw] at h
    rw [congrFun hw 0] at h
    exact h
  intro z v
  change a x (fun i => (z : ℂ) • v i) = Bidegree.bidegreeCharacter 1 0 z * a x v
  rw [hEval,hEval]
  simp only [Bidegree.bidegreeCharacter,pow_one,pow_zero,mul_one]
  change κ⁻¹ * x.val⁻¹ * ((z : ℂ) * v 0) = (z : ℂ) * (κ⁻¹ * x.val⁻¹ * v 0)
  ring

/-- The same normalized differential as an element of the native
holomorphic de Rham complex of the punctured plane. -/
def normalizedHolomorphicMeridian :
    Holomorphic.DeRhamComplex.forms ℂ puncturedPlane 1 := by
  let a : ManifoldBidegree.PureManifoldForm ℂ puncturedPlane 1 0 :=
    ⟨normalizedLogarithmicForm.val, normalizedLogarithmicForm_pure⟩
  refine ⟨a,Holomorphic.DeRhamComplex.dDoublePrime_zero_of_derivative_pure 1 a ?_⟩
  change ManifoldBidegree.HasManifoldBidegree ℂ puncturedPlane 2 0
    (Algebra.SmoothManifoldForm.d normalizedLogarithmicForm.val).val
  rw [normalizedLogarithmicForm.property]
  exact (0 : ManifoldBidegree.PureManifoldForm ℂ puncturedPlane 2 0).hasManifoldBidegree

theorem normalizedHolomorphicMeridian_inclusion :
    Holomorphic.DeRhamComplex.inclusion ℂ puncturedPlane 1 normalizedHolomorphicMeridian =
      normalizedLogarithmicForm.val := rfl

theorem normalizedHolomorphicMeridian_closed :
    Holomorphic.DeRhamComplex.differential ℂ puncturedPlane 1 normalizedHolomorphicMeridian = 0 := by
  apply Holomorphic.HolomorphicPullback.inclusion_injective 2
  rw [map_zero,Holomorphic.DeRhamComplex.inclusion_differential,normalizedHolomorphicMeridian_inclusion]
  exact normalizedLogarithmicForm.property

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]

/-- Integration of the holomorphic logarithmic differential pulled back
by a genuine nonvanishing normal equation is the ordinary meridian pullback. -/
theorem holomorphicMeridianPullback_betti (f : X → puncturedPlane)
    (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,ℂ) ∞ f) :
    let F := Holomorphic.DeRhamComplex.inclusion E X 1
      (Holomorphic.HolomorphicPullback.pullback f hf 1 normalizedHolomorphicMeridian)
    ∃ hF : Algebra.SmoothManifoldForm.d F = 0,
      smoothClosedFormBettiClass 1 ⟨F,hF⟩ =
        Functor.singularCohomologyPullback C (TopCat.ofHom ⟨f,hf.continuous⟩) 1
          normalizedMeridianBettiClass := by
  let a := ClosedPullback.manifoldClosedFormsPullback f
    (Holomorphic.contMDiff_real_of_complex hf) 1 normalizedLogarithmicForm
  have hA : Holomorphic.DeRhamComplex.inclusion E X 1
      (Holomorphic.HolomorphicPullback.pullback f hf 1 normalizedHolomorphicMeridian) = a.val := by
    rw [Holomorphic.HolomorphicPullback.pullback_inclusion,normalizedHolomorphicMeridian_inclusion]
    rfl
  refine ⟨hA.symm ▸ a.property,?_⟩
  have ha : smoothClosedFormBettiClass 1 a =
      Functor.singularCohomologyPullback C (TopCat.ofHom ⟨f,hf.continuous⟩) 1
        normalizedMeridianBettiClass := by
    rw [smoothClosedFormBettiClass_pullback _ (Holomorphic.contMDiff_real_of_complex hf),
      smoothClosedFormBettiClass_normalizedLogarithmicForm]
  exact (congrArg (smoothClosedFormBettiClass 1) (Subtype.ext hA)).trans ha

#print axioms normalizedHolomorphicMeridian_closed
#print axioms holomorphicMeridianPullback_betti

end
end MumfordUpstream.LogarithmicMeridian
