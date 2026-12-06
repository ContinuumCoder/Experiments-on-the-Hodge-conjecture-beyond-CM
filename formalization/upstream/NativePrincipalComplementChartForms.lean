import MumfordUpstream.AnalyticAffineLogFractionSquare
import MumfordUpstream.NativePrincipalComplementChart
import MumfordUpstream.HolomorphicFormChartTransport
import MumfordUpstream.AnalyticChartHolomorphicFraction

/-! The actual Cartier form in the native punctured normal chart is
the quotient of its ambient holomorphic numerator by the normal coordinate. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace KaehlerDifferential
open MumfordUpstream.AffineNativeForms MumfordUpstream.AnalyticGlobalSmul
open MumfordUpstream.HolomorphicFormChartTransport MumfordUpstream.LogarithmicMeridian
open MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable (A : Type) [CommRing A] [Algebra ℂ A] [Module.Free A Ω[A⁄ℂ]]

private abbrev Y := affineOver A
private abbrev D (g : A) := affineDivisorSchemeInclusion A g
private abbrev E (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] :=
  RegularSmoothness.NativeModel X

variable [IsIntegral (Y A).left] [Smooth (Y A).hom]
  {U : Over complexBase} [IsIntegral U.left] [Smooth U.hom]
  (j : U ⟶ Y A) [IsOpenImmersion j.left]
  {N : Type} [NormedAddCommGroup N] [NormedSpace ℂ N] [NormedSpace ℝ N]
  [IsScalarTower ℝ ℂ N] [FiniteDimensional ℂ N]
  (Q : OpenPartialHomeomorph (schemeComplexPoints (Y A)) (N × ℂ))
  (hQ : ContMDiffOn 𝓘(ℂ,E (Y A)) 𝓘(ℂ,N × ℂ) ω Q Q.source)
  (hQ' : ContMDiffOn 𝓘(ℂ,N × ℂ) 𝓘(ℂ,E (Y A)) ω Q.symm Q.target)
  (hComplement : ∀ z ∈ Q.source, (Q z).2 ≠ 0 ↔ z ∈ Set.range (schemeComplexPoints.map j))

private abbrev S := (⟨Q.source,Q.open_source⟩ : Opens (schemeComplexPoints (Y A)))
private abbrev T := (⟨Q.target,Q.open_target⟩ : Opens (N × ℂ))
private abbrev P := normalChartPuncturedOpen (T A Q)
private abbrev R := principalComplementChartSource j Q

def normalizedAmbientChartDiffeomorph : Diffeomorph 𝓘(ℂ,E (Y A)) 𝓘(ℂ,N × ℂ) (S A Q) (T A Q) ∞ :=
  partialChartDiffeomorph Q ∞ (hQ.of_le le_top) (hQ'.of_le le_top)

def normalizedComplementChartDiffeomorph : Diffeomorph 𝓘(ℂ,E U) 𝓘(ℂ,N × ℂ) (R A j Q) (P A Q) ∞ :=
  let e := principalComplementChartDiffeomorph j Q hComplement hQ hQ'
  ⟨e.toEquiv,e.contMDiff.of_le le_top,e.symm.contMDiff.of_le le_top⟩

private theorem puncturedChart_le : P A Q ≤ T A Q := fun _ h => h.1

include hComplement hQ hQ' in
private theorem complementChart_square :
    (analyticOpenRestriction j (S A Q)) ∘ ⇑(normalizedComplementChartDiffeomorph A j Q hQ hQ' hComplement).symm =
      ⇑(normalizedAmbientChartDiffeomorph A Q hQ hQ').symm ∘ Opens.inclusion (puncturedChart_le A Q) := by
  let e := normalizedAmbientChartDiffeomorph A Q hQ hQ'
  let c := normalizedComplementChartDiffeomorph A j Q hQ hQ' hComplement
  funext x
  apply e.injective
  change e (analyticOpenRestriction j (S A Q) (c.symm x)) = e (e.symm (Opens.inclusion (puncturedChart_le A Q) x))
  rw [e.apply_symm_apply]
  exact Subtype.ext (congrArg (fun z : P A Q => z.val) (c.apply_symm_apply x))

/-- In the actual normal chart, multiplying the log form by the literal
normal coordinate gives the ordinary numerator restricted to its complement. -/
theorem analyticAffineLogFraction_chart (q : ℕ) (g : A) (hg : IsRegular g)
    (h : ∀ x, D A g x ∉ j.left.opensRange)
    (hEquation : ∀ z ∈ Q.source, (Q z).2 = RegularFunctions.globalEvaluation z (affineTopEquation A g))
    (a : ((StructureMorphism.algebraicModuleHolomorphicAnalytification (Y A)).obj
      (affineCartierLogModule A q g hg)).val.obj (op (S A Q))) :
    let e := normalizedAmbientChartDiffeomorph A Q hQ hQ'
    let c := normalizedComplementChartDiffeomorph A j Q hQ hQ' hComplement
    let i := Opens.inclusion (puncturedChart_le A Q)
    let hi := contMDiff_inclusion (I := 𝓘(ℂ,N × ℂ)) (n := ∞) (puncturedChart_le A Q)
    let C : DeRhamComplex.forms (E U) (R A j Q) q :=
      (analyticCartierLogComplementMap j (D A g) q (affineDivisorSchemeInclusion_invertible A g hg) h).val.app
        (op (S A Q)) a
    let W : DeRhamComplex.forms (E (Y A)) (S A Q) q :=
      (affineAnalyticCartierNumerator A g q hg).val.app (op (S A Q)) a
    chartNormalCoordinate (P A Q) • HolomorphicPullback.pullback c.symm c.symm.contMDiff q C =
      HolomorphicPullback.pullback i hi q (HolomorphicPullback.pullback e.symm e.symm.contMDiff q W) := by
  intro e c i hi C W
  let f := analyticOpenRestriction j (S A Q)
  let hf := analyticOpenRestriction_contMDiff j (S A Q)
  let r : C^∞⟮𝓘(ℂ,E (Y A)), S A Q; 𝓘(ℂ), ℂ⟯ :=
    analyticGlobalFunctionOn (Y A) (affineTopEquation A g) (S A Q)
  let r' : C^∞⟮𝓘(ℂ,E U), R A j Q; 𝓘(ℂ), ℂ⟯ :=
    (ModulePushforwardSquare.analyticHolomorphicStructurePullback j).hom.app (op (S A Q)) r
  have hs : HolomorphicPullback.pullback f hf q W = r' • C :=
    ConcreteCategory.congr_hom (congrArg (fun k => k.val.app (op (S A Q)))
      (analyticAffineLogFraction_square A j q g hg h)) a
  have hr : r'.comp ⟨c.symm,c.symm.contMDiff⟩ = chartNormalCoordinate (P A Q) := by
    apply ContMDiffMap.ext
    intro x
    change r' (c.symm x) = x.val.2
    rw [show r' (c.symm x) = r (f (c.symm x)) from
      ModulePushforwardSquare.analyticHolomorphicStructurePullback_apply j (S A Q) r (c.symm x)]
    rw [show r (f (c.symm x)) =
      RegularFunctions.globalEvaluation (f (c.symm x)).val (affineTopEquation A g) from
      analyticGlobalFunctionOn_value (Y A) (affineTopEquation A g) (S A Q) (f (c.symm x))]
    change RegularFunctions.globalEvaluation (schemeComplexPoints.map j (c.symm x).val) (affineTopEquation A g) = _
    exact (hEquation _ (c.symm x).property).symm.trans
      (congrArg (fun z : P A Q => z.val.2) (c.apply_symm_apply x))
  calc
    _ = HolomorphicPullback.pullback c.symm c.symm.contMDiff q (r' • C) := by
      rw [ManifoldHolomorphicModules.pullback_function_smul,hr]
    _ = HolomorphicPullback.pullback c.symm c.symm.contMDiff q
        (HolomorphicPullback.pullback f hf q W) := congrArg _ hs.symm
    _ = _ := by
      have he : f ∘ ⇑c.symm = ⇑e.symm ∘ i := complementChart_square A j Q hQ hQ' hComplement
      rw [← HolomorphicPullback.pullback_comp, ← HolomorphicPullback.pullback_comp]
      simp only [he]

#print axioms analyticAffineLogFraction_chart

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
