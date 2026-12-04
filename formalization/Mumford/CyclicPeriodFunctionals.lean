import Mumford.CyclicPeriodPathPotential
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! Finite words in actual covering paths, and their linear period
functionals on a velocity and the correction by the holomorphic line. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Set Metric MeasureTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

abbrev BranchVelocityAndScale := (IncidenceIndex → ℂ) × ℂ

def periodCoefficient (b : CoverType) (p : IncidenceIndex → ℂ) (t : ℂ) : BranchVelocityAndScale →ₗ[ℂ] ℂ :=
  (∑ i : IncidenceIndex, (periodWeight b i / (t - p i)) • ((LinearMap.proj i).comp (LinearMap.fst ℂ _ _))) -
    LinearMap.snd ℂ _ _

theorem periodCoefficient_off_branches (b : CoverType) (p : IncidenceIndex → ℂ) (t : ℂ) (ht : t ∉ range p)
    (v : BranchVelocityAndScale) : periodCoefficient b p t v =
      (periodVelocityPolynomial b p v.1).eval t / (markedDivisorPolynomial p).eval t - v.2 := by
  rw [periodVelocityPolynomial_eval_divisor b p v.1 t ht]
  simp only [periodCoefficient,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    LinearMap.proj_apply,LinearMap.fst_apply,LinearMap.snd_apply,smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem continuousOn_periodCoefficient (b : CoverType) (p : IncidenceIndex → ℂ) (v : BranchVelocityAndScale) :
    ContinuousOn (fun t => periodCoefficient b p t v) (range p)ᶜ := by
  simp only [periodCoefficient,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    LinearMap.proj_apply,LinearMap.fst_apply,LinearMap.snd_apply,smul_eq_mul]
  refine (continuousOn_finsetSum _ fun i _ => ?_).sub continuousOn_const
  have hD : ContinuousOn (fun t : ℂ => t - p i) (range p)ᶜ := (continuous_id.sub continuous_const).continuousOn
  exact (continuousOn_const.div hD
    (fun t ht => sub_ne_zero.mpr (fun e => ht ⟨i,e.symm⟩))).mul continuousOn_const

variable {b : CoverType} {p : IncidenceIndex → ℂ}

private theorem pathIntegrand_intervalIntegrable (P : CoverIntervalPath b p) (v : BranchVelocityAndScale) :
    IntervalIntegrable (fun t => deriv P.base t * (periodCoefficient b p (P.base t) v / P.lift t)) volume 0 1 := by
  have hLift (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : P.lift t ≠ 0 := by
    intro e
    have h := P.covering_eq t ht
    rw [e,zero_pow b.coverDegree_ne_zero] at h
    exact unbranched_coverEvaluation_ne_zero b p _ (P.avoids_branches t ht) h.symm
  exact (P.continuous_velocity.mul (((continuousOn_periodCoefficient b p v).comp P.continuous_base
    P.avoids_branches).div P.continuous_lift hLift)).intervalIntegrable

def CoverIntervalPath.periodLinearMap (P : CoverIntervalPath b p) : BranchVelocityAndScale →ₗ[ℂ] ℂ where
  toFun v := P.integral (fun t => periodCoefficient b p t v)
  map_add' v w := by
    simp only [CoverIntervalPath.integral,map_add,add_div,mul_add]
    exact intervalIntegral.integral_add (pathIntegrand_intervalIntegrable P v) (pathIntegrand_intervalIntegrable P w)
  map_smul' c v := by
    simp only [RingHom.id_apply,CoverIntervalPath.integral,map_smul,smul_eq_mul,mul_div_assoc]
    have h (t : ℝ) : deriv P.base t * (c * (periodCoefficient b p (P.base t) v / P.lift t)) =
        c * (deriv P.base t * (periodCoefficient b p (P.base t) v / P.lift t)) := by ring
    simp only [h,intervalIntegral.integral_const_mul]

/-- A finite directed word in genuine paths and their formal reverses. -/
inductive CoverPeriodWord : unbranchedCover b p → unbranchedCover b p → Type
  | nil (x) : CoverPeriodWord x x
  | segment (P : CoverIntervalPath b p) : CoverPeriodWord P.start P.finish
  | append {x y z} : CoverPeriodWord x y → CoverPeriodWord y z → CoverPeriodWord x z
  | reverse {x y} : CoverPeriodWord x y → CoverPeriodWord y x

def CoverPeriodWord.periodLinearMap {x y : unbranchedCover b p} :
    CoverPeriodWord x y → BranchVelocityAndScale →ₗ[ℂ] ℂ
  | .nil _ => 0
  | .segment P => P.periodLinearMap
  | .append P Q => P.periodLinearMap + Q.periodLinearMap
  | .reverse P => -P.periodLinearMap

abbrev ClosedPeriodWord (b : CoverType) (p : IncidenceIndex → ℂ) := Σ x : unbranchedCover b p, CoverPeriodWord x x

theorem exists_periodWord_of_periodChain (v : BranchVelocityAndScale) {q : ℂ → ℂ}
    (hQ : EqOn q (fun t => periodCoefficient b p t v) (range p)ᶜ)
    {x y : unbranchedCover b p} {a : ℂ} (h : CoverPeriodChain q x y a) :
    ∃ W : CoverPeriodWord x y, W.periodLinearMap v = a := by
  induction h with
  | refl x => exact ⟨.nil x,rfl⟩
  | path P =>
    refine ⟨.segment P,?_⟩
    apply intervalIntegral.integral_congr
    intro t ht
    exact congrArg (fun k => deriv P.base t * (k / P.lift t)) (hQ (P.avoids_branches t ht)).symm
  | trans _ _ h₁ h₂ =>
    obtain ⟨P,hP⟩ := h₁
    obtain ⟨Q,hQ⟩ := h₂
    exact ⟨.append P Q,congrArg₂ (· + ·) hP hQ⟩
  | reverse _ h₁ =>
    obtain ⟨P,hP⟩ := h₁
    exact ⟨.reverse P,congrArg Neg.neg hP⟩

/-- A finite collection of actual closed words detects the common kernel
of all their period functionals on the velocity space. -/
theorem exists_finite_closedPeriodWords_detect_all (b : CoverType) (p : IncidenceIndex → ℂ)
    {M : Type} [AddCommGroup M] [Module ℂ M] [Module.Finite ℂ M] (j : M →ₗ[ℂ] BranchVelocityAndScale) :
    ∃ S : Finset (ClosedPeriodWord b p), S.card ≤ Module.finrank ℂ M ∧ ∀ v : M,
      (∀ W ∈ S, W.2.periodLinearMap (j v) = 0) → ∀ W : ClosedPeriodWord b p, W.2.periodLinearMap (j v) = 0 := by
  classical
  let f (W : ClosedPeriodWord b p) := W.2.periodLinearMap.comp j
  obtain ⟨T,hT,hCard,hSpan,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℂ (range f)
  let lift (l : T) : ClosedPeriodWord b p := Classical.choose (hT l.property)
  have hLift (l : T) : f (lift l) = l.val := Classical.choose_spec (hT l.property)
  refine ⟨T.attach.image lift,?_,fun v hV W => ?_⟩
  · have hr : T.card ≤ Module.finrank ℂ M := by
      rw [hCard,← Module.finrank_linearMap_self ℂ ℂ M]
      exact Submodule.finrank_le _
    exact Finset.card_image_le.trans (Finset.card_attach.trans_le hr)
  let eval : (M →ₗ[ℂ] ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun l => l v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hTker : (T : Set (M →ₗ[ℂ] ℂ)) ⊆ eval.ker := by
    intro l hl
    let l' : T := ⟨l,hl⟩
    have hmem : lift l' ∈ T.attach.image lift := Finset.mem_image.mpr ⟨l',Finset.mem_attach _ _,rfl⟩
    change l v = 0
    exact (congrArg (fun m : M →ₗ[ℂ] ℂ => m v) (hLift l')).symm.trans (hV _ hmem)
  have hz : f W ∈ Submodule.span ℂ (range f) := Submodule.subset_span ⟨W,rfl⟩
  rw [← hSpan] at hz
  exact (Submodule.span_le.mpr hTker) hz

#print axioms exists_finite_closedPeriodWords_detect_all
#print axioms exists_periodWord_of_periodChain

end

end Mumford.CyclicPeriodField
