import Mathlib.Analysis.ODE.PicardLindelof

/-! The fixed-point construction gives a jointly continuous family of
local solutions, specialized here to an autonomous equation. -/

namespace Mumford.Cubic

open Set Metric ODE
open scoped NNReal

noncomputable section
set_option maxHeartbeats 2100000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Jointly continuous solutions on the full interval where the
Picard hypotheses hold. -/
theorem picardContinuousFamily (f : ℝ → E → E) {tMin tMax : ℝ}
    (t₀ : Icc tMin tMax) (x₀ : E) {a r L K : ℝ≥0}
    (hP : IsPicardLindelof f t₀ x₀ a r L K) :
    ∃ Φ : C(closedBall x₀ r × Icc tMin tMax,E),
      (∀ x : closedBall x₀ r, Φ (x,t₀) = x.val) ∧
      ∀ (x : closedBall x₀ r) (t : ℝ) (ht : t ∈ Ioo tMin tMax),
        HasDerivAt (fun u => Φ (x,projIcc tMin tMax (t₀.property.1.trans t₀.property.2) u))
          (f t (Φ (x,⟨t,⟨ht.1.le,ht.2.le⟩⟩))) t := by
  choose α hα using fun x : closedBall x₀ r => FunSpace.exists_isFixedPt_next hP x.property
  obtain ⟨B,hB⟩ := FunSpace.exists_forall_closedBall_funSpace_dist_le_mul hP
  let Ψ (y : closedBall x₀ r × Icc tMin tMax) : E := α y.1 y.2
  have hl : LipschitzWith (L + B) Ψ := LipschitzWith.of_dist_le_mul fun x y => by
    have htime : dist (α x.1 x.2) (α x.1 y.2) ≤ (L : ℝ) * dist x.2 y.2 :=
      (α x.1).lipschitzWith.dist_le_mul _ _
    have hspace : dist (α x.1 y.2) (α y.1 y.2) ≤ (B : ℝ) * dist x.1 y.1 :=
      (ContinuousMap.dist_apply_le_dist (f := (α x.1).toContinuousMap)
        (g := (α y.1).toContinuousMap) y.2).trans (hB _ _ x.1.property y.1.property _ _ (hα _) (hα _))
    calc
      dist (Ψ x) (Ψ y) ≤ dist (α x.1 x.2) (α x.1 y.2) + dist (α x.1 y.2) (α y.1 y.2) :=
        dist_triangle _ _ _
      _ ≤ _ := (add_le_add htime hspace).trans (by
        rw [NNReal.coe_add,add_mul,Prod.dist_eq]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) L.property)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) B.property))
  let Φ : C(closedBall x₀ r × Icc tMin tMax,E) := ⟨Ψ,hl.continuous⟩
  refine ⟨Φ,?_,?_⟩
  · intro x
    change α x t₀ = x.val
    rw [← FunSpace.next_apply₀ hP x.property (α x),hα x]
  · intro x t ht
    let F := (α x).compProj
    have hmem (u : ℝ) (hu : u ∈ Icc tMin tMax) : F u ∈ closedBall x₀ a :=
      FunSpace.compProj_mem_closedBall (α x) hP.mul_max_le (t := u)
    have hde := hasDerivWithinAt_picard_Icc t₀.property hP.continuousOn_uncurry
      (FunSpace.continuous_compProj (α x)).continuousOn hmem x.val
      (t := t) ⟨ht.1.le,ht.2.le⟩
    have he : EqOn (picard f t₀ x.val F) F (Icc tMin tMax) := by
      intro u hu
      have hh := congrArg (fun β : FunSpace t₀ x₀ r L => β ⟨u,hu⟩) (hα x)
      change picard f t₀ x.val F u = α x ⟨u,hu⟩ at hh
      exact hh.trans (FunSpace.compProj_of_mem (α := α x) hu).symm
    have hd := (hde.congr (fun u hu => (he hu).symm) (he ⟨ht.1.le,ht.2.le⟩).symm).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
    rw [FunSpace.compProj_of_mem (α := α x) ⟨ht.1.le,ht.2.le⟩] at hd
    exact hd

/-- The local Picard solution is continuous jointly in the initial point
and the time and differentiable in the time on the open interval. -/
theorem autonomousLocalFlow_continuous
    (f : E → E) (x₀ : E) (hf : ContDiffAt ℝ 1 f x₀) :
    ∃ (ε : ℝ) (hε : 0 < ε) (r : ℝ≥0) (_ : 0 < r)
      (Φ : C(closedBall x₀ r × Icc (-ε) ε,E)),
      (∀ x : closedBall x₀ r, Φ (x, ⟨0, by constructor <;> linarith⟩) = x.val) ∧
      ∀ (x : closedBall x₀ r) (t : ℝ) (ht : t ∈ Ioo (-ε) ε),
        HasDerivAt (fun u => Φ (x,projIcc (-ε) ε (by linarith) u))
          (f (Φ (x, ⟨t,⟨ht.1.le,ht.2.le⟩⟩))) t := by
  obtain ⟨ε,hε,a,r,L,K,hr,hPic⟩ := IsPicardLindelof.of_contDiffAt_one hf
  have hε' : -ε ≤ ε := by linarith
  let t₀ : Icc (-ε) ε := ⟨0,by constructor <;> linarith⟩
  have hP : IsPicardLindelof (fun (_ : ℝ) => f) t₀ x₀ a r L K := by
    have h := hPic 0
    refine ⟨fun t ht => h.lipschitzOnWith t (by simpa using ht),
      fun x hx => continuousOn_const,fun t ht => h.norm_le t (by simpa using ht),?_⟩
    simpa [t₀] using h.mul_max_le
  obtain ⟨Φ,h₀,hD⟩ := picardContinuousFamily (fun (_ : ℝ) => f) t₀ x₀ hP
  exact ⟨ε,hε,r,hr,Φ,h₀,hD⟩

#print axioms picardContinuousFamily
#print axioms autonomousLocalFlow_continuous

end
end Mumford.Cubic
