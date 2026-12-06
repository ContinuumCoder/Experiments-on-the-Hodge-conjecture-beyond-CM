import MumfordUpstream.LogarithmicEquationProduct
import MumfordUpstream.LogarithmicPivotAlternation
import MumfordUpstream.LogarithmicNormalTopForm
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! Evaluation of the actual logarithmic wedge on a product normal chart. -/

namespace MumfordUpstream.LogarithmicMeridian

open CategoryTheory Set TopologicalSpace
open OAI.Analysis.DifferentialForms.Manifold
open OAI.Analysis.Foundations.NormedSpaceWedgeCovectors.ContinuousAlternatingMap
open OAI.AlgebraicTopology.Kunneth
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicGeometry.CycleClass.Geometric
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo
open scoped Manifold ContDiff

noncomputable section

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {V T : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedSpace ℂ T] [IsScalarTower ℝ ℂ T]

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [NormedSpace ℂ T] [IsScalarTower ℝ ℂ T] in
private theorem openTangent_linear {W : Opens V} {D : Opens T}
    (f : W → D) (hf : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, T) ∞ f)
    (L : V →L[ℝ] T) (hL : ∀ x, (f x).val = L x.val) (x : W)
    (v : TangentSpace 𝓘(ℝ, V) x) :
    OpenEquivalence.openTangentEquiv (f x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, T) f x v) =
      L (OpenEquivalence.openTangentEquiv x v) := by
  let i := (Subtype.val : W → V)
  let j := (Subtype.val : D → T)
  have hi : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ i := contMDiff_subtype_val
  have hj : ContMDiff 𝓘(ℝ, T) 𝓘(ℝ, T) ∞ j := contMDiff_subtype_val
  have h₁ := mfderiv_comp (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, T)) (I'' := 𝓘(ℝ, T)) x
    (hj.mdifferentiable (by simp) (f x)) (hf.mdifferentiable (by simp) x)
  have h₂ := mfderiv_comp (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, T)) x
    (g := L) (f := i) L.differentiableAt.mdifferentiableAt (hi.mdifferentiable (by simp) x)
  have he : j ∘ f = L ∘ i := funext hL
  rw [he,h₂,mfderiv_eq_fderiv,L.fderiv] at h₁
  change mfderiv 𝓘(ℝ, T) 𝓘(ℝ, T) j (f x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, T) f x v) =
    L (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) i x v)
  exact congrArg (fun l : V →L[ℝ] T => l v) h₁.symm

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] [NormedSpace ℂ T] [IsScalarTower ℝ ℂ T] in
private theorem openTangent_nested_linear {W : Opens V} {U : Opens W} {D : Opens T}
    (f : U → D) (hf : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, T) ∞ f)
    (L : V →L[ℝ] T) (hL : ∀ x, (f x).val = L x.val.val) (x : U)
    (v : TangentSpace 𝓘(ℝ, V) x) :
    OpenEquivalence.openTangentEquiv (f x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, T) f x v) =
      L (OpenEquivalence.openTangentEquiv x.val
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val : U → W) x v)) := by
  let i := (Subtype.val : U → W)
  let i₀ := (Subtype.val : W → V)
  let j := (Subtype.val : D → T)
  have hi : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ i := contMDiff_subtype_val
  have hi₀ : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ i₀ := contMDiff_subtype_val
  have hj : ContMDiff 𝓘(ℝ, T) 𝓘(ℝ, T) ∞ j := contMDiff_subtype_val
  have h₁ := mfderiv_comp (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, T)) (I'' := 𝓘(ℝ, T)) x
    (hj.mdifferentiable (by simp) (f x)) (hf.mdifferentiable (by simp) x)
  have h₂ := mfderiv_comp (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, T)) x
    (g := L) (f := i₀ ∘ i) L.differentiableAt.mdifferentiableAt
    ((hi₀.comp hi).mdifferentiable (by simp) x)
  have h₃ := mfderiv_comp (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, V)) x
    (hi₀.mdifferentiable (by simp) (i x)) (hi.mdifferentiable (by simp) x)
  have he : j ∘ f = L ∘ (i₀ ∘ i) := funext hL
  rw [he,h₂,h₃,mfderiv_eq_fderiv,L.fderiv] at h₁
  change mfderiv 𝓘(ℝ, T) 𝓘(ℝ, T) j (f x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, T) f x v) =
    L (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) i₀ (i x) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) i x v))
  exact congrArg (fun l : V →L[ℝ] T => l v) h₁.symm

private abbrev κ : ℂ := 2 * (Real.pi : ℂ) * Complex.I

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
private theorem alternating_smul {n : ℕ}
    (a : ContinuousMultilinearMap ℝ (fun _ : Fin n => V) ℂ) (c : ℂ) :
    Alternatization.alternatizationCLM V ℂ (Fin n) (c • a) =
      c • Alternatization.alternatizationCLM V ℂ (Fin n) a := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [Alternatization.alternatizationCLM_apply, ContinuousMultilinearMap.alternatization_apply_apply,
    ContinuousAlternatingMap.smul_apply, smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl (fun _ _ => smul_comm _ _ _)

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
private theorem covectorWedge_smul_left {n m : ℕ}
    (R : V [⋀^Fin n]→L[ℝ] ℂ) (S : V [⋀^Fin m]→L[ℝ] ℂ) (c : ℂ) :
    CovectorWedge.Constructions.covectorWedge (c • R) S =
      c • CovectorWedge.Constructions.covectorWedge R S := by
  unfold CovectorWedge.Constructions.covectorWedge
  rw [CovectorWedge.Constructions.covectorProduct_smul_left,alternating_smul,smul_comm]

omit [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] in
private theorem covectorWedge_smul_right {n m : ℕ}
    (R : V [⋀^Fin n]→L[ℝ] ℂ) (S : V [⋀^Fin m]→L[ℝ] ℂ) (c : ℂ) :
    CovectorWedge.Constructions.covectorWedge R (c • S) =
      c • CovectorWedge.Constructions.covectorWedge R S := by
  unfold CovectorWedge.Constructions.covectorWedge
  rw [CovectorWedge.Constructions.covectorProduct_smul_right,alternating_smul,smul_comm]

/-- The actual logarithmic wedge has its native normal-first
determinant evaluation. The tangential form comes by smooth pullback
along the linear projection, so its coefficient is constant in the
normal direction. -/
theorem normalizedLogarithmicWedge_product_apply {q : ℕ}
    (W : Opens V) (U : Opens W) (D : Opens T)
    (normal : V →L[ℂ] ℂ) (π : V →L[ℂ] T)
    (r : W → D) (hr : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, T) ∞ r)
    (hπ : ∀ x, (r x).val = π x.val)
    (f : U → puncturedPlane) (hf : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ f)
    (hNormal : ∀ x, (f x).val = normal x.val.val)
    (L : Fin q → T →L[ℂ] ℂ) (g : T → ℂ)
    (hg : ContDiffOn ℝ ∞ g D) (x : U)
    (v : Fin (1+q) → TangentSpace 𝓘(ℝ, V) x) :
    ManifoldWedge.Constructions.manifoldWedge
      (Algebra.SmoothManifoldForm.pullback f hf normalizedLogarithmicForm.val)
      (Algebra.SmoothManifoldForm.pullback (r ∘ (Subtype.val : U → W))
        (hr.comp (contMDiff_subtype_val (U := U)))
        (scalarTopForm D (wedgeCovectors ℂ T L) g hg)) x v =
      (κ⁻¹ * (normal x.val.val)⁻¹ * g (π x.val.val)) *
        (wedgeCovectors ℂ V
          (Fin.addCases (fun _ : Fin 1 => normal) (fun i : Fin q => (L i).comp π)))
          (fun i => OpenEquivalence.openTangentEquiv x.val
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val : U → W) x (v i))) := by
  let : NormedAddCommGroup (TangentSpace 𝓘(ℝ, V) x) := inferInstanceAs (NormedAddCommGroup V)
  let : NormedSpace ℝ (TangentSpace 𝓘(ℝ, V) x) := inferInstanceAs (NormedSpace ℝ V)
  let A := (OpenEquivalence.openTangentEquiv x.val).toContinuousLinearMap.comp
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val : U → W) x)
  let normalVolume := (wedgeCovectors ℂ V (fun _ : Fin 1 => normal)).restrictScalars ℝ
  let Wπ := (wedgeCovectors ℂ V (fun i : Fin q => (L i).comp π)).restrictScalars ℝ
  have h₁ : Algebra.SmoothManifoldForm.pullback f hf normalizedLogarithmicForm.val x =
      (κ⁻¹ * (normal x.val.val)⁻¹) • normalVolume.compContinuousLinearMap A := by
    apply ContinuousAlternatingMap.ext
    intro u
    rw [Algebra.SmoothManifoldForm.pullback_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply,
      normalizedLogarithmicForm_apply,ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    simp only [Function.comp_apply]
    rw [openTangent_nested_linear f hf (normal.restrictScalars ℝ) hNormal x, hNormal x]
    change _ = (κ⁻¹ * (normal x.val.val)⁻¹) * wedgeCovectors ℂ V (fun _ : Fin 1 => normal) (fun i => A (u i))
    rw [wedgeCovectors_apply_eq_det,Matrix.det_fin_one]
    rfl
  have h₂ : Algebra.SmoothManifoldForm.pullback (r ∘ (Subtype.val : U → W))
      (hr.comp (contMDiff_subtype_val (U := U)))
      (scalarTopForm D (wedgeCovectors ℂ T L) g hg) x =
      g (π x.val.val) • Wπ.compContinuousLinearMap A := by
    apply ContinuousAlternatingMap.ext
    intro u
    unfold scalarTopForm
    rw [Algebra.SmoothManifoldForm.pullback_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply,
      OpenEquivalence.smoothOpenManifoldEquiv_apply, OpenD.SmoothOpenForm.ofRaw_apply]
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have he (i : Fin q) :
        OpenEquivalence.openTangentEquiv ((r ∘ (Subtype.val : U → W)) x)
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, T) (r ∘ (Subtype.val : U → W)) x (u i)) = π (A (u i)) :=
      openTangent_nested_linear _ (hr.comp (contMDiff_subtype_val (U := U))) (π.restrictScalars ℝ)
        (fun y => hπ y.val) x (u i)
    change g (r x.val).val * wedgeCovectors ℂ T L
      (fun i => OpenEquivalence.openTangentEquiv ((r ∘ (Subtype.val : U → W)) x)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, T) (r ∘ (Subtype.val : U → W)) x (u i))) =
      g (π x.val.val) * wedgeCovectors ℂ V (fun i : Fin q => (L i).comp π) (fun i => A (u i))
    rw [hπ, wedgeCovectors_compContinuousLinearMap]
    congr 1
    exact congrArg (wedgeCovectors ℂ T L) (funext he)
  rw [ManifoldWedge.Constructions.manifoldWedge_apply,h₁,h₂,
    covectorWedge_smul_left,covectorWedge_smul_right,CovectorWedge.Constructions.covectorWedge_pullback]
  have hw := covectorWedge_restrictScalars_wedgeCovectors 1 q
    (Fin.addCases (fun _ : Fin 1 => normal) (fun i : Fin q => (L i).comp π))
  change _ = _ at hw
  simp only [Fin.addCases_left, Fin.addCases_right] at hw
  rw [hw,ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  change _ * (_ * _) = (_ * _) * _
  exact (mul_assoc _ _ _).symm

#print axioms normalizedLogarithmicWedge_product_apply

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev Q := ModuleCat.of ℚ ℚ

variable [FiniteDimensional ℂ T]

/-- The closed tangential top form supplied by a complex-differentiable
coefficient and the specified covectors. -/
def tangentClosed (D : Opens T) {q : ℕ}
    (L : Fin q → T →L[ℂ] ℂ) (g : T → ℂ)
    (hg : ContDiffOn ℝ ∞ g D) (hHol : DifferentiableOn ℂ g D)
    (hDim : Module.finrank ℂ T < q+1) :
    ManifoldDeRham.manifoldClosedForms T D q :=
  ⟨scalarTopForm D (wedgeCovectors ℂ T L) g hg,
    scalarTopForm_closed D (wedgeCovectors ℂ T L) g hg hHol hDim⟩

theorem normalizedClosedLogarithmicWedge_product_apply {q : ℕ}
    (W : Opens V) (U : Opens W) (D : Opens T)
    (normal : V →L[ℂ] ℂ) (π : V →L[ℂ] T)
    (r : W → D) (hr : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, T) ∞ r)
    (hπ : ∀ x, (r x).val = π x.val)
    (f : U → puncturedPlane) (hf : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ f)
    (hNormal : ∀ x, (f x).val = normal x.val.val)
    (L : Fin q → T →L[ℂ] ℂ) (g : T → ℂ)
    (hg : ContDiffOn ℝ ∞ g D) (hHol : DifferentiableOn ℂ g D)
    (hDim : Module.finrank ℂ T < q+1) (x : U)
    (v : Fin (1+q) → TangentSpace 𝓘(ℝ, V) x) :
    (ClosedManifoldWedge.Constructions.closedManifoldWedge
      (ClosedPullback.manifoldClosedFormsPullback f hf 1 normalizedLogarithmicForm)
      (ClosedPullback.manifoldClosedFormsPullback (r ∘ (Subtype.val : U → W))
        (hr.comp (contMDiff_subtype_val (U := U))) q
        (tangentClosed D L g hg hHol hDim))).val x v =
      (κ⁻¹ * (normal x.val.val)⁻¹ * g (π x.val.val)) *
        (wedgeCovectors ℂ V
          (Fin.addCases (fun _ : Fin 1 => normal) (fun i : Fin q => (L i).comp π)))
          (fun i => OpenEquivalence.openTangentEquiv x.val
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val : U → W) x (v i))) :=
  normalizedLogarithmicWedge_product_apply W U D normal π r hr hπ f hf hNormal L g hg x v

/-- The ordinary Betti connecting image of an actual local top form
with its normal-first coordinate evaluation. The regular extending
summand contributes zero, leaving the complex normal Thom class
multiplied by the closed tangential coefficient. -/
theorem localLogarithmicProduct_Betti_boundary {q : ℕ}
    (W : Opens V) (U : Opens W) (D : Opens T)
    (normal : V →L[ℂ] ℂ) (π : V →L[ℂ] T)
    (r : W → D) (hr : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, T) ∞ r)
    (hπ : ∀ x, (r x).val = π x.val)
    (h : TopCat.of W ⟶ TopCat.of ℂ) (hh : ∀ x : W, h x = normal x.val)
    (hU : Set.MapsTo h (U : Set W) ({0}ᶜ : Set ℂ))
    (hf : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ (logarithmicEquationRestriction h U hU))
    (L : Fin q → T →L[ℂ] ℂ) (g : T → ℂ)
    (hg : ContDiffOn ℝ ∞ g D) (hHol : DifferentiableOn ℂ g D)
    (hDim : Module.finrank ℂ T < q+1)
    (form : ManifoldDeRham.manifoldClosedForms V U (1+q))
    (regular : ManifoldDeRham.manifoldClosedForms V W (1+q))
    (hForm : ∀ (x : U) (v : Fin (1+q) → TangentSpace 𝓘(ℝ, V) x),
      form.val x v =
        (κ⁻¹ * (normal x.val.val)⁻¹ * g (π x.val.val)) *
          (wedgeCovectors ℂ V
            (Fin.addCases (fun _ : Fin 1 => normal) (fun i : Fin q => (L i).comp π)))
            (fun i => OpenEquivalence.openTangentEquiv x.val
              (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val : U → W) x (v i))) +
          (Algebra.SmoothManifoldForm.pullback (Subtype.val : U → W)
            (contMDiff_subtype_val (U := U)) regular.val) x v) :
    RelativeSequence.relativeCohomologyConnecting C (TopCat.of W) (U : Set W) (1+q)
      (smoothClosedFormBettiClass (E := V) (X := ↥U) (1+q) form) =
      RelativeCupCohomology.Cycles.relativeCohomologyCast C (TopCat.of W) (U : Set W)
        (by omega : (1+1) + q = 1+q+1)
        (RelativeCupCohomology.Cycles.relativeAbsoluteCohomologyCup (R := ℂ) (TopCat.of W)
          (U : Set W) 2 q
          (rationalToComplexRelativeCohomology (TopCat.of W) (U : Set W) 2
            ((-WindingResidue.Constructions.ExponentialCocycle.windingNormalCoefficient) •
              RelativeSequence.relativeSingularCohomologyMap Q h hU 2
                WindingResidue.Constructions.ExponentialCocycle.planeNormalClass))
          (smoothClosedFormBettiClass q (ClosedPullback.manifoldClosedFormsPullback r hr q
            (tangentClosed D L g hg hHol hDim)))) := by
  let f := logarithmicEquationRestriction h U hU
  let beta := tangentClosed D L g hg hHol hDim
  let alpha := ClosedPullback.manifoldClosedFormsPullback r hr q beta
  let i := (Subtype.val : U → W)
  let hi := (contMDiff_subtype_val (I := 𝓘(ℝ, V)) (U := U) (n := ∞))
  let wedge := ClosedManifoldWedge.Constructions.closedManifoldWedge
    (ClosedPullback.manifoldClosedFormsPullback f hf 1 normalizedLogarithmicForm)
    (ClosedPullback.manifoldClosedFormsPullback i hi q alpha)
  have hEq : form = wedge + ClosedPullback.manifoldClosedFormsPullback i hi (1+q) regular := by
    apply Subtype.ext
    apply Algebra.SmoothManifoldForm.ext
    intro x
    apply ContinuousAlternatingMap.ext
    intro v
    have hEval := normalizedLogarithmicWedge_product_apply W U D normal π r hr hπ f hf
      (fun y => hh y.val) L g hg x v
    have hWedge : wedge.val x v =
        (κ⁻¹ * (normal x.val.val)⁻¹ * g (π x.val.val)) *
          (wedgeCovectors ℂ V
            (Fin.addCases (fun _ : Fin 1 => normal) (fun i : Fin q => (L i).comp π)))
            (fun i => OpenEquivalence.openTangentEquiv x.val
              (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val : U → W) x (v i))) := by
      change (ManifoldWedge.Constructions.manifoldWedge
        (Algebra.SmoothManifoldForm.pullback f hf normalizedLogarithmicForm.val)
        (ClosedPullback.manifoldClosedFormsPullback i hi q alpha).val) x v = _
      have hComp := ClosedPullback.manifoldClosedFormsPullback_comp i hi r hr q beta
      change ClosedPullback.manifoldClosedFormsPullback (r ∘ i) (hr.comp hi) q beta =
        ClosedPullback.manifoldClosedFormsPullback i hi q alpha at hComp
      rw [← hComp]
      exact hEval
    change form.val x v = wedge.val x v + (Algebra.SmoothManifoldForm.pullback i hi regular.val) x v
    rw [hWedge]
    exact hForm x v
  rw [hEq,complexConnecting_smoothClosedFormBettiClass_add_regular]
  exact normalizedLogarithmicWedge_complex_Thom_boundary h U hU hf q alpha

#print axioms localLogarithmicProduct_Betti_boundary

/-- A closed local logarithmic form with its actual coordinate volume
and its relative Betti class. This version constructs the form from
the closed tangential and regular coefficients. -/
theorem exists_localLogarithmicProduct_Betti_boundary {q : ℕ}
    (W : Opens V) (U : Opens W) (D : Opens T)
    (normal : V →L[ℂ] ℂ) (π : V →L[ℂ] T)
    (r : W → D) (hr : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, T) ∞ r)
    (hπ : ∀ x, (r x).val = π x.val)
    (h : TopCat.of W ⟶ TopCat.of ℂ) (hh : ∀ x : W, h x = normal x.val)
    (hU : Set.MapsTo h (U : Set W) ({0}ᶜ : Set ℂ))
    (hf : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ (logarithmicEquationRestriction h U hU))
    (L : Fin q → T →L[ℂ] ℂ) (g : T → ℂ)
    (hg : ContDiffOn ℝ ∞ g D) (hHol : DifferentiableOn ℂ g D)
    (hDim : Module.finrank ℂ T < q+1)
    (regular : ManifoldDeRham.manifoldClosedForms V W (1+q)) :
    ∃ (form : ManifoldDeRham.manifoldClosedForms V U (1+q))
      (residue : ManifoldDeRham.manifoldClosedForms V W q),
      (∀ (x : U) (v : Fin (1+q) → TangentSpace 𝓘(ℝ, V) x),
        form.val x v =
          (κ⁻¹ * (normal x.val.val)⁻¹ * g (π x.val.val)) *
            (wedgeCovectors ℂ V
              (Fin.addCases (fun _ : Fin 1 => normal) (fun i : Fin q => (L i).comp π)))
              (fun i => OpenEquivalence.openTangentEquiv x.val
                (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (Subtype.val : U → W) x (v i))) +
            (Algebra.SmoothManifoldForm.pullback (Subtype.val : U → W)
              (contMDiff_subtype_val (U := U)) regular.val) x v) ∧
      RelativeSequence.relativeCohomologyConnecting C (TopCat.of W) (U : Set W) (1+q)
        (smoothClosedFormBettiClass (E := V) (X := ↥U) (1+q) form) =
        RelativeCupCohomology.Cycles.relativeCohomologyCast C (TopCat.of W) (U : Set W)
          (by omega : (1+1) + q = 1+q+1)
          (RelativeCupCohomology.Cycles.relativeAbsoluteCohomologyCup (R := ℂ) (TopCat.of W)
            (U : Set W) 2 q
            (rationalToComplexRelativeCohomology (TopCat.of W) (U : Set W) 2
              ((-WindingResidue.Constructions.ExponentialCocycle.windingNormalCoefficient) •
                RelativeSequence.relativeSingularCohomologyMap Q h hU 2
                  WindingResidue.Constructions.ExponentialCocycle.planeNormalClass))
            (smoothClosedFormBettiClass q residue)) := by
  let f := logarithmicEquationRestriction h U hU
  let i := (Subtype.val : U → W)
  let hi := (contMDiff_subtype_val (I := 𝓘(ℝ, V)) (U := U) (n := ∞))
  let beta := tangentClosed D L g hg hHol hDim
  let alpha := ClosedPullback.manifoldClosedFormsPullback r hr q beta
  let alphaU := ClosedPullback.manifoldClosedFormsPullback (r ∘ i) (hr.comp hi) q beta
  let logForm := ClosedPullback.manifoldClosedFormsPullback f hf 1 normalizedLogarithmicForm
  let wedge := ClosedManifoldWedge.Constructions.closedManifoldWedge logForm alphaU
  refine ⟨wedge + ClosedPullback.manifoldClosedFormsPullback i hi (1+q) regular,alpha,?_,?_⟩
  · intro x v
    have he := normalizedClosedLogarithmicWedge_product_apply W U D normal π r hr hπ
      f hf (fun y => hh y.val) L g hg hHol hDim x v
    exact congrArg (fun c : ℂ => c + (Algebra.SmoothManifoldForm.pullback i hi regular.val) x v) he
  · refine (complexConnecting_smoothClosedFormBettiClass_add_regular U (1+q) wedge regular).trans ?_
    have hComp : alphaU = ClosedPullback.manifoldClosedFormsPullback i hi q alpha :=
      ClosedPullback.manifoldClosedFormsPullback_comp i hi r hr q beta
    unfold wedge
    rw [hComp]
    exact normalizedLogarithmicWedge_complex_Thom_boundary h U hU hf q alpha

#print axioms exists_localLogarithmicProduct_Betti_boundary

end
end MumfordUpstream.LogarithmicMeridian
