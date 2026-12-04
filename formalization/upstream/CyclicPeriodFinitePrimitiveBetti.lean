import Mumford.CyclicPeriodBoundaryPeriods
import OAI.Analysis.DifferentialForms.Manifold.OpenEquivalence
import OAI.AlgebraicTopology.DeRham.Comparison.LocallyConstantZeroForms
import OAI.AlgebraicTopology.DeRham.Comparison.SimplexIntegrationCochain
import OAI.AlgebraicTopology.DeRham.Comparison.SmoothSimplexAugmentation
import OAI.AlgebraicTopology.Cohomology.Singular.GlobalSmoothComparison
import OAI.AlgebraicTopology.Cohomology.Singular.RepresentativesNaturality

/-! # The first eigenform's finite-branch primitive in singular cochains -/

namespace Mumford.CyclicPeriodField

open CategoryTheory TopologicalSpace Filter Topology Metric Set HomologicalComplex
open Mumford.Cubic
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
private abbrev D (U : Opens ℂ) := ManifoldDeRham.manifoldDeRhamComplex ℂ U
private abbrev K (U : Opens ℂ) := ManifoldSmooth.manifoldSmoothCochains ℂ C U
private abbrev I (U : Opens ℂ) := SimplexIntegrationCochain.smoothSimplexIntegrationCochainMap ℂ U
private abbrev B (U : Opens ℂ) := GlobalSmoothComparison.manifoldSmoothCohomologyIso ℂ U 1

/-- The given scalar primitive as a zero-form on a complex coordinate open. -/
def finiteChartPrimitiveForm (U : Opens ℂ) (P : ℂ → ℂ) (hP : ContDiffOn ℝ ∞ P U) : OpenD.SmoothOpenForm U 0 :=
  OpenD.SmoothOpenForm.ofRaw U (fun z => ContinuousAlternatingMap.constOfIsEmpty ℝ ℂ (Fin 0) (P z))
    ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℂ ℂ (Fin 0)).contDiff.comp_contDiffOn hP)

private theorem finiteChartPrimitiveForm_apply (U : Opens ℂ) (P : ℂ → ℂ) (hP : ContDiffOn ℝ ∞ P U)
    (z : U) (v : Fin 0 → ℂ) : finiteChartPrimitiveForm U P hP z v = P z := rfl

/-- The differential of the chosen local eigenform primitive has the
complex branch coefficient, as an actual real-linear one-form. -/
theorem finiteChartPrimitiveForm_d_apply (U : Opens ℂ) (P : ℂ → ℂ) (hP : ContDiffOn ℝ ∞ P U)
    (z : U) (v : Fin 1 → ℂ) (a : ℂ) (hd : HasDerivAt P a z.val) :
    OpenD.SmoothOpenForm.d (finiteChartPrimitiveForm U P hP) z v = a * v 0 := by
  let F := finiteChartPrimitiveForm U P hP
  let g := LocallyConstantZeroForms.zeroFormScalarExtension F
  have hg : g =ᶠ[𝓝 z.val] P := by
    filter_upwards [U.isOpen.mem_nhds z.property] with x hx
    let w : U := ⟨x, hx⟩
    exact (LocallyConstantZeroForms.zeroFormScalarExtension_apply F w).trans
      (finiteChartPrimitiveForm_apply U P hP w 0)
  change OpenD.SmoothOpenForm.d F z v = _
  rw [LocallyConstantZeroForms.d_openZeroForm_apply]
  change fderiv ℝ g z.val (v 0) = a * v 0
  rw [hg.fderiv_eq, (hd.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp [mul_comm]

/-- Integrate a closed chart one-form in ordinary complex singular cohomology. -/
def finiteChartBettiClass (U : Opens ℂ) (form : cochainCocycles (D U) 1) :
    Basic.singularCohomology C (TopCat.of U) 1 :=
  (B U).inv (cochainClass (K U) 1 (RepresentativesNaturality.cochainCocycleMap (I U) 1 form))

private theorem integral_exact_is_boundary (U : Opens ℂ) (P : (D U).X 0)
    (form : cochainCocycles (D U) 1) (hform : form.val = (D U).d 0 1 P) :
    (RepresentativesNaturality.cochainCocycleMap (I U) 1 form).val = (K U).d 0 1 ((I U).f 0 P) := by
  change (I U).f 1 form.val = (K U).d 0 1 ((I U).f 0 P)
  rw [hform]
  exact (ConcreteCategory.congr_hom ((I U).comm 0 1) P).symm

/-- The ordinary Betti class vanishes because the primitive gives the
literal zero-cochain primitive of its smooth integration cocycle. -/
theorem finiteChartBettiClass_eq_zero_of_primitive (U : Opens ℂ) (P : (D U).X 0)
    (form : cochainCocycles (D U) 1) (hform : form.val = (D U).d 0 1 P) : finiteChartBettiClass U form = 0 := by
  let c := RepresentativesNaturality.cochainCocycleMap (I U) 1 form
  have hzero := (cochainClass_eq_iff_exists_succ (K U) 0 c 0).mpr ⟨(I U).f 0 P, by
    change (K U).d 0 1 ((I U).f 0 P) = c.val - 0
    rw [sub_zero]
    exact (integral_exact_is_boundary U P form hform).symm⟩
  change (B U).inv (cochainClass (K U) 1 c) = 0
  rw [hzero, map_zero]
  exact (B U).inv.hom.map_zero

/-- On a genuine smooth singular path the boundary of the local primitive
is its value at the terminal vertex minus its value at the initial vertex. -/
theorem finiteChartPrimitive_simplex (U : Opens ℂ) (P : Algebra.SmoothManifoldForm ℂ U 0)
    (σ : (ManifoldSmooth.manifoldSmoothSingularSubcomplex ℂ U).toSSet _⦋1⦌) :
    SmoothSimplexIntegration.smoothSimplexIntegration σ P.d =
      P (TopCat.toSSetObj₀Equiv (((ManifoldSmooth.manifoldSmoothSingularSubcomplex ℂ U).toSSet.δ 0) σ).val) 0 -
      P (TopCat.toSSetObj₀Equiv (((ManifoldSmooth.manifoldSmoothSingularSubcomplex ℂ U).toSSet.δ 1) σ).val) 0 := by
  rw [SmoothSimplexStokes.smoothSimplexStokes (n := 0) σ P, Fin.sum_univ_two]
  simp only [SmoothSimplexAugmentation.smoothSimplexIntegration_zero, Fin.val_zero, Fin.val_one,
    pow_zero, one_smul, pow_one, neg_one_zsmul, sub_eq_add_neg]

/-- The actual first eigenform has zero ordinary Betti class on a
punctured finite branch disk, with the original normalized coefficient. -/
theorem finite_firstEigenform_localBetti (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (i : IncidenceIndex) :
    ∃ (r : ℝ) (_hr : 0 < r) (u : ℂ → ℂ),
      let U : Opens ℂ := ⟨Metric.ball 0 r \ {0}, Metric.isOpen_ball.sdiff isClosed_singleton⟩
      ∃ form : cochainCocycles (D U) 1,
        (∀ (z : U) (v : Fin 1 → ℂ),
          let t := branchParameter b p i z.val
          let y := z.val * u t
          t ∉ range p ∧ y ^ b.coverDegree = (coverBranchPolynomial b p).eval t ∧
            ((OpenEquivalence.smoothOpenManifoldEquiv U 1).symm form.val) z v =
              (((ramificationIndex b i : ℂ) * z.val ^ (ramificationIndex b i - 1)) / y) * v 0) ∧
        finiteChartBettiClass U form = 0 := by
  obtain ⟨u, P, _, _, hP, hD⟩ := finite_firstEigenform_primitive b p hp i
  have hS : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ P z := hP.eventually_analyticAt
  rw [eventually_nhdsWithin_iff] at hD
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff.mp (hS.and hD)
  let U : Opens ℂ := ⟨Metric.ball 0 r \ {0}, Metric.isOpen_ball.sdiff isClosed_singleton⟩
  have hSmooth : ContDiffOn ℝ ∞ P U := by
    intro z hz
    have hAz : AnalyticAt ℂ P z := (hB (Metric.mem_ball.mp hz.1)).1
    have hAzR : AnalyticAt ℝ P z := hAz.restrictScalars
    exact hAzR.contDiffAt.contDiffWithinAt
  let F := finiteChartPrimitiveForm U P hSmooth
  let A : (D U).X 0 := OpenEquivalence.smoothOpenManifoldEquiv U 0 F
  let form : cochainCocycles (D U) 1 := ⟨(D U).d 0 1 A, (mem_cochainCocycles_iff _ _ _).mpr (by
    rw [← ConcreteCategory.comp_apply, HomologicalComplex.d_comp_d]
    rfl)⟩
  refine ⟨r, hr, u, form, ?_, finiteChartBettiClass_eq_zero_of_primitive U A form rfl⟩
  intro z v
  have hPuncture := (hB (Metric.mem_ball.mp z.property.1)).2 z.property.2
  refine ⟨hPuncture.1, hPuncture.2.1, ?_⟩
  have hD' : form.val = OpenEquivalence.smoothOpenManifoldEquiv U 1 (OpenD.SmoothOpenForm.d F) := by
    change (D U).d 0 1 A = _
    rw [ManifoldDeRham.manifoldDeRhamComplex_d_apply]
    exact OpenEquivalence.smoothOpenManifoldEquiv_d F
  rw [hD', LinearEquiv.symm_apply_apply]
  exact finiteChartPrimitiveForm_d_apply U P hSmooth z v _ hPuncture.2.2

#print axioms finiteChartPrimitive_simplex
#print axioms finite_firstEigenform_localBetti

end

end Mumford.CyclicPeriodField
