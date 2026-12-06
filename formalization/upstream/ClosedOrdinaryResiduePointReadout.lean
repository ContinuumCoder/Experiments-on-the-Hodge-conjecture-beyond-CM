import MumfordUpstream.AnalyticEmptyBoundaryUnitReadout
import MumfordUpstream.AnalyticExteriorChartEvaluation
import MumfordUpstream.HolomorphicFormPointEvaluation
import MumfordUpstream.AffineAnalyticResidueComparison

/-! Local evaluation of the canonical analytification of an ordinary
algebraic exterior coefficient on a Zariski open. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite KaehlerDifferential
open MumfordUpstream.CubicProjectiveExteriorSections MumfordUpstream.HolomorphicFreeModuleGenerators
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

variable (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom]
  (A : X.left.Opens) (V : Opens (schemeComplexPoints X))
  (hV : V ≤ Open.AffineIsoEvaluation.analyticOpen X A)

private abbrev N := RegularSmoothness.NativeModel X
private abbrev M (q : ℕ) := exteriorModuleSheaf X q
private abbrev H (q : ℕ) := AnalytifiedForm.analyticHolomorphicFormModuleSheaf X q
private abbrev h (q : ℕ) := (Analytification.Term.analytifiedExteriorHolomorphicIso X q).hom
private abbrev R := StructureMorphism.holomorphicModuleDirectImage X
private abbrev adj := StructureMorphism.holomorphicModuleAnalytificationAdjunction X
private abbrev F (q : ℕ) := AnalytifiedForm.exteriorToHolomorphicModuleSheafMap X q
private abbrev J (q : ℕ) := SheafSections.holomorphicSheafSectionIso (N X) (schemeComplexPoints X) V q

variable (q : ℕ)

theorem closedOrdinaryUnitReadout_symbolZariski
    (w : Algebraic.Forms.Form Γ(X.left,A) q) :
    (J X V q).inv (closedOrdinaryUnitReadout (X := X) q A V hV
      (nativeExteriorSection X q A (Exterior.Forms.exteriorFormsEquiv Γ(X.left,A) q w))) =
    HolomorphicPullback.pullback (Opens.inclusion hV)
      (contMDiff_inclusion (I := 𝓘(ℂ,N X)) (n := ∞) hV) q
      ((Algebraic.Holomorphic.openHolomorphicCochainMap X A).f q w) := by
  let a := nativeExteriorSection X q A (Exterior.Forms.exteriorFormsEquiv Γ(X.left,A) q w)
  let r : op (Open.AffineIsoEvaluation.analyticOpen X A) ⟶ op V := (homOfLE hV).op
  let a₀ := ((adj X).unit.app (M X q)).val.app (op A) a
  let e := J X V q
  have hUnit : (h X q).val.app (op (Open.AffineIsoEvaluation.analyticOpen X A)) a₀ =
      (F X q).app A a := by
    have he : (adj X).unit.app (M X q) ≫ (R X).map (h X q) = F X q :=
      ((adj X).homEquiv_unit _ _ (h X q)).symm.trans
        (AnalytifiedForm.analytifiedExteriorToHolomorphicModuleMap_adjunction X q)
    exact congrArg (fun z => z.val.app (op A) a) he
  have hSymbol : (F X q).app A a = (Algebraic.Holomorphic.openHolomorphicCochainMap X A).f q w := by
    let P := exteriorModulePresheaf X q
    let α := (PresheafOfModules.sheafificationAdjunction (𝟙 X.left.ringCatSheaf.obj))
    let v := Exterior.Forms.exteriorFormsEquiv Γ(X.left,A) q w
    have h₁ := congrArg (fun m => m.app (op A) v)
      ((α.homEquiv_unit P _ (F X q)).symm.trans
        (AnalytifiedForm.exteriorToHolomorphicModuleSheafMap_normalization X q))
    exact h₁.trans (AnalytifiedForm.exteriorToHolomorphicModuleApp_normalization X A q w)
  change e.inv (e.hom ((h X q).val.app (op V) (((StructureMorphism.algebraicModuleHolomorphicAnalytification X).obj
    (M X q)).val.map r a₀))) = _
  have hc := ConcreteCategory.congr_hom e.hom_inv_id
    ((h X q).val.app (op V) (((StructureMorphism.algebraicModuleHolomorphicAnalytification X).obj (M X q)).val.map r a₀))
  refine hc.trans ?_
  exact (PresheafOfModules.naturality_apply (h X q).val r a₀).trans
    (congrArg ((H X q).val.map r) (hUnit.trans hSymbol))

#print axioms closedOrdinaryUnitReadout_symbolZariski

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  (S : Opens B) (e : S → V) (he : ContMDiff 𝓘(ℂ,B) 𝓘(ℂ,N X) ∞ e)

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev chartOpenMap : S → Open.AffineIsoEvaluation.analyticOpen X A := Opens.inclusion hV ∘ e

include he in
private theorem chartOpenMap_contMDiff :
    ContMDiff 𝓘(ℂ,B) 𝓘(ℂ,N X) ∞ (chartOpenMap X A V hV S e) :=
  (contMDiff_inclusion (I := 𝓘(ℂ,N X)) (n := ∞) hV).comp he

/-- Local algebraic functions evaluated after the given analytic chart. -/
def analyticChartOpenEvaluation : Γ(X.left,A) →ₐ[ℂ] C(S,ℂ) :=
  (ContinuousMap.compRightAlgHom ℂ ℂ
    ⟨chartOpenMap X A V hV S e,(chartOpenMap_contMDiff X A V hV S e he).continuous⟩).comp
    (Open.AffineIsoEvaluation.sectionEvaluationOn X A)

theorem analyticChartOpenEvaluation_holomorphic (a : Γ(X.left,A)) :
    ContMDiff 𝓘(ℂ,B) 𝓘(ℂ) ∞ (analyticChartOpenEvaluation X A V hV S e he a) :=
  (OAI.AlgebraicGeometry.HodgeConjecture.CMExtraction.HolomorphicSections.Kaehler.sectionEvaluationOn_holomorphic
    X A a).comp (chartOpenMap_contMDiff X A V hV S e he)

theorem analyticChartOpenEvaluation_smooth (a : Γ(X.left,A)) :
    ContMDiff 𝓘(ℝ,B) 𝓘(ℝ,ℂ) ∞ (analyticChartOpenEvaluation X A V hV S e he a) :=
  Holomorphic.contMDiff_real_of_complex (analyticChartOpenEvaluation_holomorphic X A V hV S e he a)

theorem closedOrdinaryUnitReadout_chart
    (w : Algebraic.Forms.Form Γ(X.left,A) q) :
    HolomorphicPullback.pullback e he q
      ((J X V q).inv (closedOrdinaryUnitReadout (X := X) q A V hV
        (nativeExteriorSection X q A (Exterior.Forms.exteriorFormsEquiv Γ(X.left,A) q w)))) =
    Factorization.Smooth.holomorphicFormMap (analyticChartOpenEvaluation X A V hV S e he)
      (analyticChartOpenEvaluation_smooth X A V hV S e he)
      (analyticChartOpenEvaluation_holomorphic X A V hV S e he) q w := by
  let φ := Open.AffineIsoEvaluation.sectionEvaluationOn X A
  let ψ := analyticChartOpenEvaluation X A V hV S e he
  have hh := FormNaturality.Smooth.holomorphicFormMap_naturality ψ
    (analyticChartOpenEvaluation_smooth X A V hV S e he) (analyticChartOpenEvaluation_holomorphic X A V hV S e he)
    φ (Open.SmoothEvaluation.sectionEvaluationOn_smooth X A)
    (OAI.AlgebraicGeometry.HodgeConjecture.CMExtraction.HolomorphicSections.Kaehler.sectionEvaluationOn_holomorphic X A)
    (AlgHom.id ℂ Γ(X.left,A)) (chartOpenMap X A V hV S e)
    (chartOpenMap_contMDiff X A V hV S e he) (fun _ _ => rfl) q w
  rw [closedOrdinaryUnitReadout_symbolZariski,← HolomorphicPullback.pullback_comp]
  rw [Algebraic.Forms.pullback_id,LinearMap.id_apply] at hh
  exact hh.symm

theorem closedOrdinaryUnitReadout_chart_point (x : S) (v : Fin q → TangentSpace 𝓘(ℝ,B) x)
    (w : ⋀[Γ(X.left,A)]^q Ω[Γ(X.left,A)⁄ℂ]) :
    holomorphicFormPointEvaluation q x v
      (HolomorphicPullback.pullback e he q
        ((J X V q).inv (closedOrdinaryUnitReadout (X := X) q A V hV (nativeExteriorSection X q A w)))) =
    smoothExteriorAt (analyticChartOpenEvaluation X A V hV S e he)
      (analyticChartOpenEvaluation_smooth X A V hV S e he) q x v w := by
  let w' := (Exterior.Forms.exteriorFormsEquiv Γ(X.left,A) q).symm w
  have hh := closedOrdinaryUnitReadout_chart X A V hV q S e he w'
  rw [LinearEquiv.apply_symm_apply] at hh
  rw [hh]
  rfl

#print axioms closedOrdinaryUnitReadout_chart_point

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
