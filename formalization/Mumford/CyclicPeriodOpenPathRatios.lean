import Mumford.CyclicPeriodClosedWordTransport
import Mumford.CyclicPeriodMultivariatePathIntegral

/-! The actual moving cyclic cover gives an open map of finite
period ratios on the slice fixing three marked branch points. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Set MeasureTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000

def normalizedBranchDirection : (Fin 5 → ℂ) →L[ℂ] (IncidenceIndex → ℂ) :=
  ((LinearMap.fst ℂ _ _).comp (normalizedPeriodTangentInclusion.comp (LinearMap.inl ℂ _ ℂ))).toContinuousLinearMap

theorem normalizedBranchDirection_fixed (x : Fin 5 → ℂ) (i : Fin 3) :
    normalizedBranchDirection x (fixedBranchIndex i) = 0 := normalizedPeriodTangentInclusion_fixed (x,0) i

theorem normalizedBranchDirection_moving (x : Fin 5 → ℂ) (i : Fin 5) :
    normalizedBranchDirection x (movingBranchIndex i) = x i := normalizedPeriodTangentInclusion_moving (x,0) i

theorem affineBranchConfiguration_normalized_eq_fromSlice (a : Fin 3 → ℂ) (x e : Fin 5 → ℂ) :
    affineBranchConfiguration (fromSlice a x) normalizedBranchDirection e = fromSlice a (x+e) := by
  funext i
  obtain ⟨j,rfl⟩ := branchIndexSplit.symm.surjective i
  rcases j with j | j
  · change affineBranchConfiguration (fromSlice a x) normalizedBranchDirection e (fixedBranchIndex j) =
      fromSlice a (x+e) (fixedBranchIndex j)
    simp [affineBranchConfiguration,normalizedBranchDirection_fixed]
  · change affineBranchConfiguration (fromSlice a x) normalizedBranchDirection e (movingBranchIndex j) =
      fromSlice a (x+e) (movingBranchIndex j)
    simp [affineBranchConfiguration,normalizedBranchDirection_moving]

/-- For either covering degree and each ordered configuration of
distinct branches, six actual closed words have normalized period ratios
with open image on the fixed-three slice. Their segments use one analytic
root of the quotient of the two actual branch equations. -/
theorem exists_open_period_ratios_from_closed_paths (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) :
    ∃ (W : Fin 6 → ClosedPeriodWord b p) (K : Set ℂ) (δ : ℝ) (u : (Fin 5 → ℂ) × ℂ → ℂ),
      IsCompact K ∧ K ⊆ (range p)ᶜ ∧ (∀ i, (W i).1.val.1 ∈ K ∧ (W i).2.baseSupport ⊆ K) ∧ 0 < δ ∧
      ContinuousOn u (Metric.ball (0 : Fin 5 → ℂ) δ ×ˢ K) ∧ (∀ t ∈ K, u (0,t) = 1) ∧
      (∀ e ∈ Metric.ball (0 : Fin 5 → ℂ) δ, ∀ t ∈ K, u (e,t) ≠ 0 ∧
        u (e,t)^b.coverDegree * (coverBranchPolynomial b p).eval t =
          (coverBranchPolynomial b (affineBranchConfiguration p normalizedBranchDirection e)).eval t) ∧
      let F := fun e i => (W i).2.transportedPeriod (fun x t => u (x,t)) e
      F 0 0 ≠ 0 ∧ ∀ V : Set (Fin 5 → ℂ), IsOpen V → 0 ∈ V →
        ∃ U : Set (Fin 5 → ℂ), IsOpen U ∧ normalizedPeriodRatios F 0 ∈ U ∧
          U ⊆ normalizedPeriodRatios F '' ((V ∩ Metric.ball 0 δ) ∩ {e | F e 0 ≠ 0}) := by
  obtain ⟨W,hW,hFirst⟩ := exists_indexed_closedPeriodWords_with_nonzero_first b p hp
  let anchors := range (fun i => (W i).1.val.1)
  let K := anchors ∪ ⋃ i, (W i).2.baseSupport
  obtain ⟨hPaths,hPathAvoid⟩ := indexedClosedWords_compact_baseSupport W
  have hK : IsCompact K := (finite_range _).isCompact.union hPaths
  have hAnchorAvoid : anchors ⊆ (range p)ᶜ := by
    rintro _ ⟨i,rfl⟩
    exact (W i).1.property.1
  have hAvoid : K ⊆ (range p)ᶜ := union_subset hAnchorAvoid hPathAvoid
  let L := normalizedBranchDirection
  let P := affineBranchConfiguration p L
  have hRootAvoid (t : ℂ) (ht : t ∈ K) : t ∉ range (P 0) := by
    simpa [P] using hAvoid ht
  obtain ⟨δ,hδ,u,hu,hOne,hRoot,hAnalytic⟩ := exists_compact_configuration_root_transport b P
    (affineBranchConfiguration_analytic p L) K hK hRootAvoid
  have hKword (i : Fin 6) : (W i).2.baseSupport ⊆ K := (subset_iUnion (fun i => (W i).2.baseSupport) i).trans subset_union_right
  have hKanchor (i : Fin 6) : (W i).1.val.1 ∈ K := Or.inl ⟨i,rfl⟩
  have hNorm (t : ℂ) (ht : t ∈ K) : u (0,t) = 1 := (hOne t ht).1
  have hRoot' (e : Fin 5 → ℂ) (he : e ∈ Metric.ball (0 : Fin 5 → ℂ) δ) (t : ℂ) (ht : t ∈ K) :
      u (e,t) ≠ 0 ∧ u (e,t)^b.coverDegree * (coverBranchPolynomial b p).eval t = (coverBranchPolynomial b (P e)).eval t := by
    simpa [P] using hRoot e he t ht
  refine ⟨W,K,δ,u,hK,hAvoid,fun i => ⟨hKanchor i,hKword i⟩,hδ,hu,hNorm,hRoot',?_,?_⟩
  · change (W 0).2.transportedPeriod (fun x t => u (x,t)) 0 ≠ 0
    rw [CoverPeriodWord.transportedPeriod_central _ _ _ K (hKword 0) hNorm]
    exact neg_ne_zero.mpr hFirst
  intro V hV hV₀
  let D (Q : CoverIntervalPath b p) : (Fin 5 → ℂ) →L[ℂ] ℂ :=
    ∫ t in (0:ℝ)..1, deriv Q.base t • reciprocalBranchDifferential b (P 0) L (Q.base t) (u (0,Q.base t) * Q.lift t)
  have hSeg (Q : CoverIntervalPath b p) (hQ : Q.base '' uIcc (0:ℝ) 1 ⊆ K) :
      HasStrictFDerivAt (Q.wordSegmentPeriod (fun x t => u (x,t))) (D Q) 0 := by
    have hPath : MapsTo Q.base (uIcc (0:ℝ) 1) K := fun _ ht => hQ ⟨_,ht,rfl⟩
    exact Q.hasStrictFDerivAt_transportedPeriod L K hPath δ hδ u hu hRoot' hAnalytic 0 (Metric.mem_ball_self hδ)
  have hD (Q : CoverIntervalPath b p) (hQ : Q.base '' uIcc (0:ℝ) 1 ⊆ K) (v : Fin 5 → ℂ) :
      D Q v = Q.periodLinearMap (normalizedPeriodTangentInclusion (v,0)) := by
    have hPath : ∀ t ∈ uIcc (0:ℝ) 1, u (0,Q.base t) = 1 := fun _ ht => hNorm _ (hQ ⟨_,ht,rfl⟩)
    change (∫ t in (0:ℝ)..1, deriv Q.base t • reciprocalBranchDifferential b (P 0) L (Q.base t) (u (0,Q.base t) * Q.lift t)) v = _
    rw [Q.transportedPeriodDerivative_zero_apply L u hPath]
    apply intervalIntegral.integral_congr
    intro t ht
    have h := periodCoefficient_off_branches b p (Q.base t) (Q.avoids_branches t ht) (normalizedPeriodTangentInclusion (v,0))
    change periodCoefficient b p (Q.base t) (normalizedPeriodTangentInclusion (v,0)) =
      (periodVelocityPolynomial b p (L v)).eval (Q.base t) / (markedDivisorPolynomial p).eval (Q.base t) - 0 at h
    exact congrArg (fun a => deriv Q.base t * (a / Q.lift t)) (h.trans (sub_zero _)).symm
  exact transportedClosedWordRatios_open W hW hFirst (fun x t => u (x,t)) 0 K hKword hNorm D hSeg hD
    (V ∩ Metric.ball 0 δ) (hV.inter Metric.isOpen_ball) ⟨hV₀,Metric.mem_ball_self hδ⟩

#print axioms exists_open_period_ratios_from_closed_paths

end

end Mumford.CyclicPeriodField
