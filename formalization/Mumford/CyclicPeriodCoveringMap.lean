import Mumford.CyclicPeriodMovingRootDerivative
import Mathlib.Topology.Covering.Basic

/-! The actual cyclic equation over the punctured line gives a covering
map, using the analytic root charts already used for its periods. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology Set Metric

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

abbrev unbranchedBase (p : IncidenceIndex → ℂ) := ↥((Set.range p)ᶜ)

abbrev unbranchedCover (b : CoverType) (p : IncidenceIndex → ℂ) :=
  coverOver b p (Set.range p)ᶜ

def unbranchedProjection (b : CoverType) (p : IncidenceIndex → ℂ)
    (x : unbranchedCover b p) : unbranchedBase p := ⟨x.val.1,x.property.1⟩

theorem continuous_unbranchedProjection (b : CoverType) (p : IncidenceIndex → ℂ) :
    Continuous (unbranchedProjection b p) := continuous_subtype_val.fst.subtype_mk _

abbrev coveringRoots (b : CoverType) := {z : ℂ // z^b.coverDegree = 1}

private theorem finite_coveringRoots (b : CoverType) : Finite (coveringRoots b) := by
  have hP : (X^b.coverDegree-C (1:ℂ) : ℂ[X]) ≠ 0 :=
    (monic_X_pow_sub_C _ b.coverDegree_ne_zero).ne_zero
  have he : {z : ℂ | z^b.coverDegree = 1} = {z : ℂ | IsRoot (X^b.coverDegree-C (1:ℂ)) z} := by
    ext z
    simp [Polynomial.IsRoot,eval_sub,eval_pow,sub_eq_zero]
  have hG : Set.Finite {z : ℂ | z^b.coverDegree = 1} := by
    rw [he]
    exact Polynomial.finite_setOfPred_isRoot hP
  exact hG.to_subtype

/-- The unbranched part of the actual Kummer curve is a native
topological covering of the marked-point complement. -/
theorem isCoveringMap_unbranchedProjection (b : CoverType) (p : IncidenceIndex → ℂ) :
    IsCoveringMap (unbranchedProjection b p) := by
  intro x
  let f := unbranchedProjection b p
  have hf := continuous_unbranchedProjection b p
  let t₀ : ℂ := x.val
  obtain ⟨u,hu,hu₀,hEval⟩ := exists_analytic_nth_root_at (fun t => (coverBranchPolynomial b p).eval t)
    t₀ b.coverDegree (polynomial_eval_analyticAt _ _) (unbranched_coverEvaluation_ne_zero b p _ x.property)
    (Nat.pos_of_ne_zero b.coverDegree_ne_zero)
  have hNonzero : ∀ᶠ t in 𝓝 t₀, u t ≠ 0 :=
    hu.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hu₀)
  obtain ⟨r,hr,hBall⟩ := Metric.eventually_nhds_iff.mp (hEval.and (hNonzero.and hu.eventually_analyticAt))
  let B := Metric.ball t₀ r
  let U : Set (unbranchedBase p) := Subtype.val ⁻¹' B
  let X := f ⁻¹' U
  have hU : IsOpen U := Metric.isOpen_ball.preimage continuous_subtype_val
  have hUX : x ∈ U := Metric.mem_ball_self hr
  have huB : ContinuousOn u B := fun t ht => (hBall (Metric.mem_ball.mp ht)).2.2.continuousAt.continuousWithinAt
  let : Finite (coveringRoots b) := finite_coveringRoots b
  have hDisc : DiscreteTopology (coveringRoots b) := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro z
    have hc : IsClosed (({z} : Set (coveringRoots b))ᶜ) := (Set.toFinite _).isClosed
    simpa only [compl_compl] using hc.isOpen_compl
  have hE (t : ℂ) (ht : t ∈ B) : u t ^ b.coverDegree = (coverBranchPolynomial b p).eval t :=
    (hBall (Metric.mem_ball.mp ht)).1
  have hn (t : ℂ) (ht : t ∈ B) : u t ≠ 0 := (hBall (Metric.mem_ball.mp ht)).2.1
  let toFun (z : X) : U × coveringRoots b :=
    (⟨f z.val,z.property⟩,⟨z.val.val.2/u z.val.val.1, by
      have ht : z.val.val.1 ∈ B := z.property
      rw [div_pow,z.val.property.2,←hE _ ht,div_self (pow_ne_zero _ (hn _ ht))]⟩)
  let invFun (z : U × coveringRoots b) : X :=
    ⟨⟨(z.1.val.val,u z.1.val.val*z.2.val),z.1.val.property,by
      rw [mul_pow,z.2.property,mul_one,hE _ z.1.property]⟩, z.1.property⟩
  have hXt : Continuous (fun z : X => z.val.val.1) := (continuous_subtype_val.comp continuous_subtype_val).fst
  have hXy : Continuous (fun z : X => z.val.val.2) := (continuous_subtype_val.comp continuous_subtype_val).snd
  have hYt : Continuous (fun z : U × coveringRoots b => z.1.val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
  have hYy : Continuous (fun z : U × coveringRoots b => z.2.val) := continuous_subtype_val.comp continuous_snd
  have hUX' : Continuous (fun z : X => u z.val.val.1) := continuousOn_univ.mp
    (huB.comp hXt.continuousOn (fun z _ => z.property))
  have hUY' : Continuous (fun z : U × coveringRoots b => u z.1.val.val) := continuousOn_univ.mp
    (huB.comp hYt.continuousOn (fun z _ => z.1.property))
  let H : X ≃ₜ U × coveringRoots b :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun z => by
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · change u z.val.val.1 * (z.val.val.2 / u z.val.val.1) = z.val.val.2
          have hz : z.val.val.1 ∈ B := z.property
          rw [←mul_div_assoc,mul_div_cancel_left₀ _ (hn _ hz)]
      right_inv := fun z => by
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          exact mul_div_cancel_left₀ _ (hn _ z.1.property)
      continuous_toFun := ((hf.comp continuous_subtype_val).subtype_mk _).prodMk
        ((hXy.div hUX' (fun z => hn _ z.property)).subtype_mk _)
      continuous_invFun := ((hYt.prodMk (hUY'.mul hYy)).subtype_mk _).subtype_mk _ }
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := coveringRoots b)
  exact ⟨hDisc,U,hUX,hU,hU.preimage hf,H,fun _ => rfl⟩

#print axioms isCoveringMap_unbranchedProjection

end

end Mumford.CyclicPeriodField
