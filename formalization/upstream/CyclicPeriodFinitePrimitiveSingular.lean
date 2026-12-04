import MumfordUpstream.CyclicPeriodFinitePrimitiveBetti
import OAI.AlgebraicTopology.Cohomology.Singular.Augmentation

/-! # Ordinary singular cochains for the finite-branch primitive -/

namespace Mumford.CyclicPeriodField

open CategoryTheory TopologicalSpace HomologicalComplex
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.Representatives
open OAI.AlgebraicTopology.DeRham.Comparison
open scoped ContDiff Manifold Simplicial

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev S (U : Opens ℂ) := Basic.singularCochains C (TopCat.of U)
private abbrev K (U : Opens ℂ) := ManifoldSmooth.manifoldSmoothCochains ℂ C U
private abbrev D (U : Opens ℂ) := ManifoldDeRham.manifoldDeRhamComplex ℂ U
private abbrev R (U : Opens ℂ) := ManifoldSmooth.manifoldSmoothCochainRestriction ℂ C U
private abbrev I (U : Opens ℂ) := SimplexIntegrationCochain.smoothSimplexIntegrationCochainMap ℂ U

/-- The value of the primitive on each ordinary singular vertex. -/
def finiteChartSingularPrimitive (U : Opens ℂ) (P : U → ℂ) : (S U).X 0 :=
  (Augmentation.singularZeroCochainPointIso C (TopCat.of U)).inv P

/-- The actual integration cocycle on smooth paths is the restriction of
the ordinary singular coboundary of the same primitive. -/
theorem finiteChartSingularPrimitive_coboundary_restrict (U : Opens ℂ)
    (A : Algebra.SmoothManifoldForm ℂ U 0) :
    (R U).f 1 ((S U).d 0 1 (finiteChartSingularPrimitive U (fun z => A z 0))) =
      (I U).f 1 ((D U).d 0 1 A) := by
  have h : (R U).f 0 (finiteChartSingularPrimitive U (fun z => A z 0)) = (I U).f 0 A := by
    let T := (ManifoldSmooth.manifoldSmoothSingularSubcomplex ℂ U).toSSet
    apply (Coefficients.degreewiseFunctionIso T C 0).toLinearEquiv.injective
    funext σ
    change (Coefficients.degreewiseFunctionIso T C 0).hom
      ((Functor.simplicialPullback C (ManifoldSmooth.manifoldSmoothInclusion ℂ U)).f 0
        (finiteChartSingularPrimitive U (fun z => A z 0))) σ =
        (Coefficients.degreewiseFunctionIso T C 0).hom ((I U).f 0 A) σ
    rw [Formulas.degreewiseFunctionIso_pullback]
    rw [← Augmentation.singularZeroCochainPointIso_apply_simplex]
    change ((Augmentation.singularZeroCochainPointIso C (TopCat.of U)).hom
      (finiteChartSingularPrimitive U (fun z => A z 0))) (TopCat.toSSetObj₀Equiv σ.val) = _
    rw [finiteChartSingularPrimitive, ← ConcreteCategory.comp_apply, Iso.inv_hom_id]
    rw [Coefficients.degreewiseFunctionIso_hom_apply,
      SimplexIntegrationCochain.smoothSimplexIntegrationCochainMap_evaluation,
      SmoothSimplexAugmentation.smoothSimplexIntegration_zero]
    rfl
  calc
    _ = (K U).d 0 1 ((R U).f 0 (finiteChartSingularPrimitive U (fun z => A z 0))) :=
      (ConcreteCategory.congr_hom ((R U).comm 0 1) _).symm
    _ = (K U).d 0 1 ((I U).f 0 A) := congrArg _ h
    _ = _ := by
      have commutes := ConcreteCategory.congr_hom ((I U).comm 0 1) (show (D U).X 0 from A)
      simpa only [ConcreteCategory.comp_apply] using commutes

/-- The ordinary singular representative evaluates on any based path as
the terminal value of the primitive minus its initial value. -/
theorem finiteChartSingularPrimitive_path (U : Opens ℂ) (P : U → ℂ) {x y : U}
    (γ : (TopCat.of U).Path x y) :
    (Coefficients.degreewiseFunctionIso (TopCat.toSSet.obj (TopCat.of U)) C 1).hom
        ((S U).d 0 1 (finiteChartSingularPrimitive U P))
        (TopCat.toSSetObj₁Equiv.symm γ.hom) = P y - P x := by
  rw [Augmentation.singularZeroCoboundary_apply]
  simp only [TopCat.δ_zero_toSSetObj₁Equiv.symm, TopCat.δ_one_toSSetObj₁Equiv.symm,
    Equiv.apply_symm_apply]
  rw [finiteChartSingularPrimitive, ← ConcreteCategory.comp_apply, Iso.inv_hom_id]
  change P (γ.hom 1) - P (γ.hom 0) = P y - P x
  rw [γ.hom₁, γ.hom₀]

#print axioms finiteChartSingularPrimitive_coboundary_restrict
#print axioms finiteChartSingularPrimitive_path

end

end Mumford.CyclicPeriodField
