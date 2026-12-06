import MumfordUpstream.LogarithmicMeridianIntegral
import OAI.AlgebraicTopology.Cohomology.Singular.GlobalSmoothComparison
import OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.WindingNormalization

/-! Betti representatives and evaluation of the analytic logarithmic class. -/

namespace MumfordUpstream.LogarithmicMeridian

open CategoryTheory Opposite TopologicalSpace
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo
open scoped Manifold Simplicial
open scoped OAI.Geometry.Foundations.ConvexStdSimplexMetric.Convexity.StdSimplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private abbrev K := TopCat.toSSet.obj (TopCat.of puncturedPlane)
private abbrev C := ModuleCat.of ℂ ℂ

/-- The ordinary Betti class defined by actual integration of
`(2πi)⁻¹ dw/w` on smooth simplices. -/
def normalizedMeridianBettiClass : Basic.singularCohomology C (TopCat.of puncturedPlane) 1 :=
  (GlobalSmoothComparison.manifoldSmoothCohomologyIso ℂ puncturedPlane 1).inv
    (Representatives.cochainClass (ManifoldSmooth.manifoldSmoothCochains ℂ C puncturedPlane) 1
      normalizedMeridianCocycle)

/-- A genuine ordinary cocycle represents the analytic class and agrees
on every smooth simplex with the actual normalized integration cochain. -/
theorem exists_normalizedMeridianBettiCocycle :
    ∃ c : Representatives.singularCocycles C (TopCat.of puncturedPlane) 1,
      Representatives.singularClass C (TopCat.of puncturedPlane) 1 c = normalizedMeridianBettiClass ∧
      (ManifoldSmooth.manifoldSmoothCochainRestriction ℂ C puncturedPlane).f 1 c.val =
        normalizedMeridianCocycle.val := by
  let L := ManifoldSmooth.manifoldSmoothCochains ℂ C puncturedPlane
  let M := Basic.singularCochains C (TopCat.of puncturedPlane)
  let f := ManifoldSmooth.manifoldSmoothCochainRestriction ℂ C puncturedPlane
  obtain ⟨c,hc⟩ := Representatives.cochainClass_surjective M 1 normalizedMeridianBettiClass
  let c' := RepresentativesNaturality.cochainCocycleMap f 1 c
  have hEq : Representatives.cochainClass L 1 c' =
      Representatives.cochainClass L 1 normalizedMeridianCocycle := by
    rw [← RepresentativesNaturality.cochainClass_naturality, hc]
    exact (GlobalSmoothComparison.manifoldSmoothCohomologyIso ℂ puncturedPlane 1).inv_hom_id_apply _
  obtain ⟨a,ha⟩ := (Representatives.cochainClass_eq_iff_exists_succ L 0 c' _).mp hEq
  let i := ManifoldSmooth.manifoldSmoothInclusion ℂ puncturedPlane
  let J := (ManifoldSmooth.manifoldSmoothSingularSubcomplex ℂ puncturedPlane).toSSet
  let g := Function.extend (i.app (op ⦋0⦌)) ((Coefficients.degreewiseFunctionIso J C 0).hom a) (fun _ => 0)
  let u := (Coefficients.degreewiseFunctionIso K C 0).inv g
  have hu : f.f 0 u = a := by
    apply (Coefficients.degreewiseFunctionIso J C 0).toLinearEquiv.injective
    funext s
    change (Coefficients.degreewiseFunctionIso J C 0).hom ((Functor.simplicialPullback C i).f 0 u) s = _
    rw [Formulas.degreewiseFunctionIso_pullback]
    have h : (Coefficients.degreewiseFunctionIso K C 0).hom u = g :=
      (Coefficients.degreewiseFunctionIso K C 0).inv_hom_id_apply g
    change ((Coefficients.degreewiseFunctionIso K C 0).hom u) (i.app _ s) = _
    rw [h]
    exact Subtype.val_injective.extend_apply _ _ s
  let w : Representatives.cochainCocycles M 1 := ⟨c.val-M.d 0 1 u, by
    rw [Representatives.mem_cochainCocycles_iff,map_sub]
    have hcz := (Representatives.mem_cochainCocycles_iff M 1 c.val).mp c.property
    have hz : M.d 1 2 (M.d 0 1 u) = 0 :=
      ConcreteCategory.congr_hom (M.d_comp_d 0 1 2) u
    rw [hcz,hz,sub_zero]⟩
  refine ⟨w,?_,?_⟩
  · change Representatives.cochainClass M 1 w = _
    rw [← hc]
    apply (Representatives.cochainClass_eq_iff_exists_succ M 0 w c).mpr
    refine ⟨-u,?_⟩
    change M.d 0 1 (-u) = c.val-M.d 0 1 u-c.val
    rw [map_neg]
    abel
  · change f.f 1 (c.val-M.d 0 1 u) = _
    rw [map_sub]
    have h := ConcreteCategory.congr_hom (f.comm 0 1) u
    change L.d 0 1 (f.f 0 u) = f.f 1 (M.d 0 1 u) at h
    rw [← h,hu,ha]
    change c'.val-(c'.val-normalizedMeridianCocycle.val) = _
    abel

/-- The ordinary class has its normalized value on the actual meridian
already on a representative that integrates every smooth simplex. -/
theorem exists_normalizedMeridianBettiCocycle_evaluate :
    ∃ c : Representatives.singularCocycles C (TopCat.of puncturedPlane) 1,
      Representatives.singularClass C (TopCat.of puncturedPlane) 1 c = normalizedMeridianBettiClass ∧
      ∀ r : ℝ, ∀ hr : 0 < r,
        Coefficients.simplicialEvaluation K C (smoothMeridian r hr).val c.val = 1 := by
  obtain ⟨c,hc,h⟩ := exists_normalizedMeridianBettiCocycle
  refine ⟨c,hc,fun r hr => ?_⟩
  let i := ManifoldSmooth.manifoldSmoothInclusion ℂ puncturedPlane
  let J := (ManifoldSmooth.manifoldSmoothSingularSubcomplex ℂ puncturedPlane).toSSet
  have he := congrArg (Coefficients.simplicialEvaluation J C (smoothMeridian r hr)) h
  rw [normalizedMeridianCocycle_evaluate] at he
  change Coefficients.simplicialEvaluation J C (smoothMeridian r hr)
    ((Functor.simplicialPullback C i).f 1 c.val) = _ at he
  rw [Formulas.evaluation_pullback_apply] at he
  exact he

#print axioms exists_normalizedMeridianBettiCocycle
#print axioms exists_normalizedMeridianBettiCocycle_evaluate

end
end MumfordUpstream.LogarithmicMeridian
