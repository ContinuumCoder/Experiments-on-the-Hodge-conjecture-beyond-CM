import OAI.Analysis.HodgeTheory.Decomposition.ComponentLaplacian
import OAI.Analysis.DifferentialForms.Manifold.CovectorAction

/-! Smooth type projectors on the native integral projective manifold. -/

namespace Mumford.Betti

open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.Analysis.DifferentialForms.Manifold.Algebra
open OAI.Analysis.DifferentialForms.Manifold.Basic
open OAI.Analysis.DifferentialForms.Manifold.ManifoldBidegree
open OAI.Analysis.HodgeTheory.Decomposition.Core.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.InfinitesimalTypeEigen.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.Projectors.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.Pointwise.Constructions
open OAI.Analysis.HodgeTheory.Decomposition.Types.Constructions

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

variable (X : IntegralProjectiveVariety)

abbrev ProjectiveForms (n : ℕ) :=
  SmoothManifoldForm X.analyticModel X.analyticSpace n

def projectiveTypeProjection (n : ℕ) (i : Bidegree n) :
    Module.End ℂ (ProjectiveForms X n) :=
  spectralProjector SmoothManifoldForm.complexAction inverseTypeCharacter
    (inverseTypeCharacter_injective n) i

private def chartEval (n : ℕ) (e : OpenPartialHomeomorph X.analyticSpace X.analyticModel)
    (y : X.analyticModel) : ProjectiveForms X n →ₗ[ℂ] (X.analyticModel [⋀^Fin n]→ₗ[ℝ] ℂ) where
  toFun a := (a.val.inChart e y).toAlternatingMap
  map_add' a b := by ext v; rfl
  map_smul' c a := by ext v; rfl

theorem projectiveTypeProjection_chart (n : ℕ) (i : Bidegree n) (a : ProjectiveForms X n)
    (e : OpenPartialHomeomorph X.analyticSpace X.analyticModel)
    (he : e ∈ atlas X.analyticModel X.analyticSpace) (y : X.analyticModel) (hy : y ∈ e.target) :
    chartEval X n e y (projectiveTypeProjection X n i a) =
      spectralProjector (algebraicAction X.analyticModel n) inverseTypeCharacter
        (inverseTypeCharacter_injective n) i (chartEval X n e y a) := by
  exact spectralProjector_intertwine SmoothManifoldForm.complexAction inverseTypeCharacter
    (inverseTypeCharacter_injective n) (algebraicAction X.analyticModel n)
    (chartEval X n e y)
    (fun z f => by
      change ((RawManifoldForm.complexAction z f.val).inChart e y).toAlternatingMap = _
      rw [RawManifoldForm.complexAction_inChart z f.val e he hy]
      rfl) i a

theorem projectiveTypeProjection_pure (n : ℕ) (i : Bidegree n) (a : ProjectiveForms X n)
    (e : OpenPartialHomeomorph X.analyticSpace X.analyticModel)
    (he : e ∈ atlas X.analyticModel X.analyticSpace) (y : X.analyticModel) (hy : y ∈ e.target) :
    chartEval X n e y (projectiveTypeProjection X n i a) ∈ algebraicPureSpace X.analyticModel n i := by
  rw [projectiveTypeProjection_chart X n i a e he y hy]
  exact spectralProjector_mem _ inverseTypeCharacter (inverseTypeCharacter_injective n)
    (algebraicPureSpace X.analyticModel n) (algebraicPureSpace_eigen X.analyticModel n)
      (algebraicPureSpace_span X.analyticModel n) i _

theorem sum_projectiveTypeProjection (n : ℕ) (a : ProjectiveForms X n) :
    (∑ i, projectiveTypeProjection X n i a) = a := by
  apply SmoothManifoldForm.ext
  intro x
  let e := chartAt X.analyticModel x
  have he := chart_mem_atlas X.analyticModel x
  have hx := mem_chart_source X.analyticModel x
  have h := sum_spectralProjector (algebraicAction X.analyticModel n) inverseTypeCharacter
    (inverseTypeCharacter_injective n) (algebraicPureSpace X.analyticModel n)
    (algebraicPureSpace_eigen X.analyticModel n) (algebraicPureSpace_span X.analyticModel n)
    (chartEval X n e (e x) a)
  have hchart : chartEval X n e (e x) (∑ i, projectiveTypeProjection X n i a) =
      chartEval X n e (e x) a := by
    rw [map_sum]
    simp_rw [projectiveTypeProjection_chart X n _ _ e he _ (e.map_source hx)]
    exact h
  have hf : (∑ i, projectiveTypeProjection X n i a : ProjectiveForms X n).val.inChart e (e x) =
      a.val.inChart e (e x) := by
    ext v
    exact congrArg (fun f : X.analyticModel [⋀^Fin n]→ₗ[ℝ] ℂ => f v) hchart
  have hp := congrArg (fun h => h.compContinuousLinearMap
    (OAI.Analysis.DifferentialForms.Manifold.Charts.chartTangentMap e x)) hf
  rwa [RawManifoldForm.inChart_comp_chartTangentMap _ e he hx,
    RawManifoldForm.inChart_comp_chartTangentMap _ e he hx] at hp

#print axioms projectiveTypeProjection_pure
#print axioms sum_projectiveTypeProjection

def projectivePureForms (n : ℕ) (i : Bidegree n) :
    Submodule ℂ (ProjectiveForms X n) :=
  ⨅ z : ℂˣ, Module.End.eigenspace (SmoothManifoldForm.complexAction z) (inverseTypeCharacter i z)

theorem mem_projectivePureForms_chart (n : ℕ) (i : Bidegree n)
    (a : ProjectiveForms X n) :
    a ∈ projectivePureForms X n i ↔
      ∀ e ∈ atlas X.analyticModel X.analyticSpace, ∀ y ∈ e.target,
        chartEval X n e y a ∈ algebraicPureSpace X.analyticModel n i := by
  rcases i with ⟨⟨p,q⟩, h⟩
  change p+q = n at h
  subst n
  change a ∈ projectivePureForms X (p+q) ⟨(p,q),rfl⟩ ↔
    HasManifoldBidegree X.analyticModel X.analyticSpace p q a.val
  rw [projectivePureForms]
  simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff, inverseTypeCharacter,
    OAI.Analysis.DifferentialForms.Manifold.Bidegree.bidegreeCharacter_inv]
  rw [OAI.Analysis.DifferentialForms.Manifold.CovectorAction.hasManifoldBidegree_iff_tangentBidegree,
    OAI.Analysis.DifferentialForms.Manifold.CovectorAction.hasTangentBidegree_iff_section_action]
  apply forall_congr'
  intro z
  exact ⟨fun h => congrArg Subtype.val h, fun h => by apply Subtype.ext; exact h⟩

private theorem projectiveTypeProjection_mem (n : ℕ) (i : Bidegree n) (a : ProjectiveForms X n) :
    projectiveTypeProjection X n i a ∈ projectivePureForms X n i :=
  (mem_projectivePureForms_chart X n i _).mpr
    (fun e he y hy => projectiveTypeProjection_pure X n i a e he y hy)

private theorem projectiveTypeProjection_of_mem (n : ℕ) (i j : Bidegree n)
    (a : ProjectiveForms X n) (ha : a ∈ projectivePureForms X n j) :
    projectiveTypeProjection X n i a = if i = j then a else 0 := by
  have h : ∀ z, SmoothManifoldForm.complexAction z a = inverseTypeCharacter j z • a := by
    simpa only [projectivePureForms, Submodule.mem_iInf, Module.End.mem_eigenspace_iff] using ha
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    exact spectralProjector_identity _ _ (inverseTypeCharacter_injective n) i a h
  · rw [if_neg hij]
    exact spectralProjector_zero _ _ (inverseTypeCharacter_injective n) i j hij a h

def projectiveRotation (n : ℕ) : Module.End ℂ (ProjectiveForms X n) :=
  ∑ i : Bidegree n, typeRotationEigenvalue i • projectiveTypeProjection X n i

theorem projectiveRotation_eigen_iff (n : ℕ) (i : Bidegree n) (a : ProjectiveForms X n) :
    projectiveRotation X n a = typeRotationEigenvalue i • a ↔
      a ∈ projectivePureForms X n i := by
  constructor
  · intro he
    have hz (j : Bidegree n) (hj : j ≠ i) : projectiveTypeProjection X n j a = 0 := by
      have h := congrArg (projectiveTypeProjection X n j) he
      have hL : projectiveTypeProjection X n j (projectiveRotation X n a) =
          typeRotationEigenvalue j • projectiveTypeProjection X n j a := by
        simp only [projectiveRotation, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
        simp_rw [projectiveTypeProjection_of_mem X n j _ _ (projectiveTypeProjection_mem X n _ a)]
        simp
      rw [hL, map_smul] at h
      have hh : (typeRotationEigenvalue j - typeRotationEigenvalue i) •
          projectiveTypeProjection X n j a = 0 := by rw [sub_smul, h, sub_self]
      exact (smul_eq_zero.mp hh).resolve_left
        (sub_ne_zero.mpr (fun h' => hj (typeRotationEigenvalue_injective n h')))
    have ha : a = projectiveTypeProjection X n i a := by
      conv_lhs => rw [← sum_projectiveTypeProjection X n a]
      exact Finset.sum_eq_single i (fun j _ hj => hz j hj) (fun hi => (hi (Finset.mem_univ i)).elim)
    rw [ha]
    exact projectiveTypeProjection_mem X n i a
  · intro ha
    simp only [projectiveRotation, LinearMap.sum_apply, LinearMap.smul_apply]
    simp_rw [projectiveTypeProjection_of_mem X n _ i a ha]
    simp

#print axioms projectiveRotation_eigen_iff

end
end Mumford.Betti
