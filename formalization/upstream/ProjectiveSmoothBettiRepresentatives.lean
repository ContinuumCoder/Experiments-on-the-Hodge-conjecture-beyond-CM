import MumfordUpstream.SmoothFormBettiNeighborhood
import MumfordUpstream.ProjectiveTwistedHarmonicRestriction

/-! Global smooth representatives of projective Betti classes and their
normalization on the actual smooth projective components. -/

namespace Mumford.SmoothFormBettiNeighborhood

open CategoryTheory
open OAI
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Component
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula.Integral
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.SimplexIntegrationCochain
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicGeometry.Comparison.Betti.CochainClasses.Homology
open OAI.AlgebraicGeometry.Comparison.Betti.Module.HomologyClasses
open MumfordUpstream.ProjectiveClosedRotationCodifferential
open scoped _root_.Manifold ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 1200
set_option maxHeartbeats 2000000

private theorem formClass_eq_deRhamClass (W : IntegralProjectiveVariety) (n : ℕ)
    (β : ManifoldDeRham.manifoldClosedForms W.analyticModel W.analyticSpace n) :
    formClass W.analyticModel W.analyticSpace n β.val β.property = W.deRhamClass n β := by
  let K := ManifoldDeRham.manifoldDeRhamComplex W.analyticModel W.analyticSpace
  let T := K.sc' (n - 1) n (n + 1)
  let e := K.isoSc' (n - 1) n (n + 1) (by cases n <;> simp) (CochainComplex.next ℕ n)
  have hβ : T.g β.val = 0 := by
    change K.d n (n+1) β.val = 0
    rw [ManifoldDeRham.manifoldDeRhamComplex_d]
    exact β.property
  let z := cycle T β.val hβ
  let u := ShortComplex.cyclesMap e.inv z
  let i := ClassRepresentatives.manifoldDeRhamClosedFormsIso W.analyticModel W.analyticSpace n
  have hi : i.hom u = β := by
    apply Subtype.ext
    rw [ClosedPullback.manifoldDeRhamClosedFormsIso_hom_coe]
    change (K.sc n).iCycles (ShortComplex.cyclesMap e.inv z) = β.val
    have hu := ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i e.inv) z
    change (K.sc n).iCycles (ShortComplex.cyclesMap e.inv z) = T.iCycles z at hu
    exact hu.trans (cycle_i T β.val hβ)
  have hc := ConcreteCategory.congr_hom
    (ClassRepresentatives.manifoldDeRhamClosedFormsIso_comp_class W.analyticModel W.analyticSpace n) u
  change W.deRhamClass n (i.hom u) = K.homologyπ n u at hc
  rw [hi] at hc
  rw [hc]
  change ShortComplex.homologyMap e.inv (T.homologyπ z) = (K.sc n).homologyπ u
  exact ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality e.inv) z

/-- The comparison used for smooth neighborhood restrictions equals the native
projective Betti comparison on the same global closed differential form. -/
theorem projectiveBettiClass_eq (W : IntegralProjectiveVariety) (n : ℕ)
    (β : ManifoldDeRham.manifoldClosedForms W.analyticModel W.analyticSpace n) :
    bettiClass W.analyticModel W.analyticSpace n β.val β.property =
      (W.deRhamBettiIso n).hom (W.deRhamClass n β) := by
  apply ((W.deRhamBettiIso_apply_eq_iff n _ _).mpr ?_).symm
  have h := smoothComparison_bettiClass W.analyticModel W.analyticSpace n β.val β.property
  rw [formClass_eq_deRhamClass] at h
  exact h.symm

abbrev projectiveClosedPullback {V W : IntegralProjectiveVariety} (f : V.toOver ⟶ W.toOver)
    (n : ℕ) :=
  ClosedPullback.manifoldClosedFormsPullback (schemeComplexPoints.map f) (V.real_contMDiff_map f ∞) n

/-- The literal pullbacks of a global closed form along the component
inclusions of the underlying smooth projective presentation. -/
def presentationClosedForm (W : IntegralProjectiveVariety) (n : ℕ)
    (β : ManifoldDeRham.manifoldClosedForms W.analyticModel W.analyticSpace n) :
    W.presentation.componentClosedForms n :=
  (W.presentation.componentClosedFormsEquiv n).symm
    (fun c => projectiveClosedPullback (W.presentation.componentInclusionOver c) n β)

theorem presentationClosedForm_apply (W : IntegralProjectiveVariety) (n : ℕ)
    (β : ManifoldDeRham.manifoldClosedForms W.analyticModel W.analyticSpace n)
    (c : irreducibleComponents W.presentation.carrier) :
    (presentationClosedForm W n β).val c =
      (projectiveClosedPullback (W.presentation.componentInclusionOver c) n β).val := by
  have h := congrFun ((W.presentation.componentClosedFormsEquiv n).apply_symm_apply
    (fun i => projectiveClosedPullback (W.presentation.componentInclusionOver i) n β)) c
  exact congrArg Subtype.val h

/-- Pulling the component family back along a morphism gives the literal
pullback of the original global form along each component's composite map. -/
theorem componentSmoothPullback_presentationClosedForm {W : IntegralProjectiveVariety}
    {P : SmoothProjectivePresentation} (f : P.toOver ⟶ W.toOver) (n : ℕ)
    (β : ManifoldDeRham.manifoldClosedForms W.analyticModel W.analyticSpace n)
    (c : irreducibleComponents P.carrier) :
    componentSmoothPullback f n (presentationClosedForm W n β).val c =
      (projectiveClosedPullback (Image.inclusion P c ≫ f) n β).val := by
  let j := imageComponent f c
  let φ := componentMorphism f c
  let ψ := W.presentation.componentInclusionOver j
  let hφ := (P.componentVariety c).real_contMDiff_map φ ∞
  let hψ := (W.presentation.componentVariety j).real_contMDiff_map ψ ∞
  change Algebra.SmoothManifoldForm.pullback (schemeComplexPoints.map φ) hφ
      ((presentationClosedForm W n β).val j) = _
  rw [presentationClosedForm_apply]
  have hFact : φ ≫ ψ = Image.inclusion P c ≫ f := componentMorphism_fac f c
  rw [← hFact]
  let hComp := (P.componentVariety c).real_contMDiff_map (φ ≫ ψ) ∞
  change Algebra.SmoothManifoldForm.pullback (schemeComplexPoints.map φ) hφ
      (Algebra.SmoothManifoldForm.pullback (schemeComplexPoints.map ψ) hψ β.val) =
    Algebra.SmoothManifoldForm.pullback (schemeComplexPoints.map (φ ≫ ψ)) hComp β.val
  have hm : (schemeComplexPoints.map (φ ≫ ψ) : (P.componentVariety c).analyticSpace → W.analyticSpace) =
      (schemeComplexPoints.map ψ) ∘ (schemeComplexPoints.map φ) := by
    funext x
    exact schemeComplexPoints.map_comp φ ψ x
  have hCongr (l r : (P.componentVariety c).analyticSpace → W.analyticSpace)
      (hl : ContMDiff 𝓘(ℝ, (P.componentVariety c).analyticModel) 𝓘(ℝ, W.analyticModel) ∞ l)
      (hr : ContMDiff 𝓘(ℝ, (P.componentVariety c).analyticModel) 𝓘(ℝ, W.analyticModel) ∞ r)
      (he : l = r) : Algebra.SmoothManifoldForm.pullback l hl β.val =
        Algebra.SmoothManifoldForm.pullback r hr β.val := by
    subst r
    rfl
  exact ((hCongr _ _ hComp (hψ.comp hφ) hm).trans
    (Algebra.SmoothManifoldForm.pullback_comp _ hφ _ hψ β.val)).symm

/-- The Betti class of the actual componentwise form is the native projective
comparison class of the original form. -/
theorem presentationClosedForm_BettiClass (W : IntegralProjectiveVariety) (n : ℕ)
    (β : ManifoldDeRham.manifoldClosedForms W.analyticModel W.analyticSpace n) :
    W.presentation.closedFormBettiClass n (presentationClosedForm W n β) =
      (W.deRhamBettiIso n).hom (W.deRhamClass n β) := by
  apply (W.presentation.componentBettiEquiv (ModuleCat.of ℂ ℂ) n).injective
  funext c
  rw [W.presentation.componentBettiEquiv_closedFormBettiClass, W.presentation.componentBettiEquiv_apply]
  unfold presentationClosedForm
  rw [LinearEquiv.apply_symm_apply]
  have h := ConcreteCategory.congr_hom
    (IntegralProjectiveVariety.deRhamBettiIso_naturality (W.presentation.componentInclusionOver c) n)
    (W.deRhamClass n β)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    IntegralProjectiveVariety.deRhamPullback_closedFormClass] at h
  exact h.symm

/-- Every Betti class has a global closed smooth representative, agreeing
with the native comparison on the corresponding presentation. -/
theorem exists_projectiveClosedRepresentative (W : IntegralProjectiveVariety) (n : ℕ)
    (a : W.complexCohomology n) :
    ∃ β : ManifoldDeRham.manifoldClosedForms W.analyticModel W.analyticSpace n,
      bettiClass W.analyticModel W.analyticSpace n β.val β.property = a ∧
      W.presentation.closedFormBettiClass n (presentationClosedForm W n β) = a := by
  obtain ⟨β, hβ⟩ := ClassRepresentatives.manifoldDeRhamFormClass_surjective
    W.analyticModel W.analyticSpace n ((W.deRhamBettiIso n).inv a)
  have h : (W.deRhamBettiIso n).hom (W.deRhamClass n β) = a := by
    change W.deRhamClass n β = (W.deRhamBettiIso n).inv a at hβ
    rw [hβ]
    exact (W.deRhamBettiIso n).toLinearEquiv.apply_symm_apply a
  exact ⟨β, (projectiveBettiClass_eq W n β).trans h, (presentationClosedForm_BettiClass W n β).trans h⟩

#print axioms exists_projectiveClosedRepresentative
#print axioms presentationClosedForm_apply
#print axioms componentSmoothPullback_presentationClosedForm

end
end Mumford.SmoothFormBettiNeighborhood
