import MumfordUpstream.AnalyticExteriorUnitSections
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.FormNaturality

/-! Holomorphic evaluation of the actual exterior sheaf on an analytic
chart uses the same evaluation map as the algebraic exterior symbols. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

attribute [local instance] sectionAlgebra ComplexCharts.complexManifold_isRealSmooth

variable (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom]

private abbrev E := RegularSmoothness.NativeModel X
private abbrev W : Opens (schemeComplexPoints X) := Open.AffineIsoEvaluation.analyticOpen X ⊤
private abbrev R := Γ(X.left,⊤)

private abbrev exteriorSymbolGlobalSection (q : ℕ) (a : Algebraic.Forms.Form (R X) q) :
    (exteriorModuleSheaf X q).val.obj (op ⊤) :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 X.left.ringCatSheaf.obj)).unit.app
    (exteriorModulePresheaf X q)).app (op ⊤) (Exterior.Forms.exteriorFormsEquiv (R X) q a)

theorem nativeExteriorRealizationOn_symbol (V : Opens (schemeComplexPoints X)) (q : ℕ)
    (a : Algebraic.Forms.Form (R X) q) :
    let h : V ≤ W X := fun _ _ => trivial
    nativeExteriorRealizationOn X V q (exteriorSymbolGlobalSection X q a) =
      HolomorphicPullback.pullback (Opens.inclusion h)
        (contMDiff_inclusion (I := 𝓘(ℂ,E X)) (n := ∞) h) q
        ((Algebraic.Holomorphic.openHolomorphicCochainMap X ⊤).f q a) := by
  intro h
  let P := exteriorModulePresheaf X q
  let A := (PresheafOfModules.sheafificationAdjunction (𝟙 X.left.ringCatSheaf.obj))
  let F := AnalytifiedForm.exteriorToHolomorphicModuleSheafMap X q
  let v := Exterior.Forms.exteriorFormsEquiv (R X) q a
  have h₁ := congrArg (fun m => m.app (op ⊤) v)
    ((A.homEquiv_unit P _ F).symm.trans (AnalytifiedForm.exteriorToHolomorphicModuleSheafMap_normalization X q))
  change F.val.app (op ⊤) ((A.unit.app P).app (op ⊤) v) =
    AnalytifiedForm.exteriorToHolomorphicModuleApp X (op ⊤) q v at h₁
  exact congrArg (HolomorphicPullback.pullback (Opens.inclusion h)
    (contMDiff_inclusion (I := 𝓘(ℂ,E X)) (n := ∞) h) q)
    (h₁.trans (AnalytifiedForm.exteriorToHolomorphicModuleApp_normalization X ⊤ q a))

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  (S : Opens B) (V : Opens (schemeComplexPoints X))
  (e : S → V) (he : ContMDiff 𝓘(ℂ,B) 𝓘(ℂ,E X) ∞ e)

private abbrev ChartMap : S → W X := Opens.inclusion (show V ≤ W X from fun _ _ => trivial) ∘ e

include he in
private theorem chartMap_contMDiff : ContMDiff 𝓘(ℂ,B) 𝓘(ℂ,E X) ∞ (ChartMap X S V e) :=
  (contMDiff_inclusion (I := 𝓘(ℂ,E X)) (n := ∞) (show V ≤ W X from fun _ _ => trivial)).comp he

def analyticChartGlobalEvaluation : R X →ₐ[ℂ] C(S,ℂ) :=
  (ContinuousMap.compRightAlgHom ℂ ℂ ⟨ChartMap X S V e,(chartMap_contMDiff X S V e he).continuous⟩).comp
    (Open.AffineIsoEvaluation.sectionEvaluationOn X ⊤)

theorem analyticChartGlobalEvaluation_holomorphic (a : R X) :
    ContMDiff 𝓘(ℂ,B) 𝓘(ℂ) ∞ (analyticChartGlobalEvaluation X S V e he a) :=
  (OAI.AlgebraicGeometry.HodgeConjecture.CMExtraction.HolomorphicSections.Kaehler.sectionEvaluationOn_holomorphic X ⊤ a).comp
    (chartMap_contMDiff X S V e he)

theorem analyticChartGlobalEvaluation_smooth (a : R X) :
    ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,ℂ) ∞ (analyticChartGlobalEvaluation X S V e he a) :=
  Holomorphic.contMDiff_real_of_complex (analyticChartGlobalEvaluation_holomorphic X S V e he a)

theorem sectionEvaluationOn_top_value (a : R X) (x : W X) :
    Open.AffineIsoEvaluation.sectionEvaluationOn X ⊤ a x = RegularFunctions.globalEvaluation x.val a := by
  let U : X.left.Opens := ⊤
  let o := Open.AffineIsoEvaluation.openPointHomeomorph X U
  let f := Open.AffineIsoEvaluation.openInclusion X U
  let y := o.symm x
  have hY : schemeComplexPoints.map f y = x.val := congrArg Subtype.val (o.apply_symm_apply x)
  have hf : f.left.appTop = U.topIso.inv :=
    (f.left.app_eq_appLE (U := ⊤)).trans (Open.AffineIsoEvaluation.openTopIso_appLE X U)
  change RegularFunctions.globalEvaluation y (U.topIso.inv a) = RegularFunctions.globalEvaluation x.val a
  exact (congrArg (RegularFunctions.globalEvaluation y) (ConcreteCategory.congr_hom hf.symm a)).trans
    ((RegularFunctions.globalEvaluation_map f y a).symm.trans
      (congrArg (fun z => RegularFunctions.globalEvaluation z a) hY))

theorem analyticChartGlobalEvaluation_value (a : R X) (x : S) :
    analyticChartGlobalEvaluation X S V e he a x = RegularFunctions.globalEvaluation (e x).val a :=
  sectionEvaluationOn_top_value X a (ChartMap X S V e x)

/-- The native holomorphic realization followed by pullback to the
actual analytic chart is direct evaluation by the transported coefficients. -/
theorem nativeExteriorRealizationOn_chart (q : ℕ) (a : Algebraic.Forms.Form (R X) q) :
    HolomorphicPullback.pullback e he q (nativeExteriorRealizationOn X V q (exteriorSymbolGlobalSection X q a)) =
      Factorization.Smooth.holomorphicFormMap (analyticChartGlobalEvaluation X S V e he)
        (analyticChartGlobalEvaluation_smooth X S V e he)
        (analyticChartGlobalEvaluation_holomorphic X S V e he) q a := by
  let φ := Open.AffineIsoEvaluation.sectionEvaluationOn X ⊤
  let ψ := analyticChartGlobalEvaluation X S V e he
  let c := ChartMap X S V e
  have h := FormNaturality.Smooth.holomorphicFormMap_naturality ψ
    (analyticChartGlobalEvaluation_smooth X S V e he) (analyticChartGlobalEvaluation_holomorphic X S V e he)
    φ (Open.SmoothEvaluation.sectionEvaluationOn_smooth X ⊤)
    (OAI.AlgebraicGeometry.HodgeConjecture.CMExtraction.HolomorphicSections.Kaehler.sectionEvaluationOn_holomorphic X ⊤)
    (AlgHom.id ℂ (R X)) c (chartMap_contMDiff X S V e he) (fun _ _ => rfl) q a
  rw [nativeExteriorRealizationOn_symbol,← HolomorphicPullback.pullback_comp]
  rw [Algebraic.Forms.pullback_id,LinearMap.id_apply] at h
  exact h.symm

#print axioms nativeExteriorRealizationOn_chart
#print axioms analyticChartGlobalEvaluation_value

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
