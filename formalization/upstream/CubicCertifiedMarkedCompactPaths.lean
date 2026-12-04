import MumfordUpstream.CubicCertifiedCompactPaths
import MumfordUpstream.CyclicPeriodSingularWordMarking
import Mumford.CyclicPeriodMarkingCharts

/-! The certified period chart continues six fixed source words under one
deck-equivariant homeomorphism of the unbranched curves at each parameter. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Filter Topology Set Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CyclicPeriodField
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private theorem periodLinearMap_first_eq_integralOne {b : CoverType} {p : IncidenceIndex → ℂ}
    {s t : unbranchedCover b p} (W : CoverPeriodWord s t) :
    W.periodLinearMap (0,-1) = W.integralOne := by
  induction W with
  | nil => rfl
  | segment P =>
    apply intervalIntegral.integral_congr
    intro t ht
    have hC : periodCoefficient b p (P.base t) (0,-1) = 1 := by
      rw [periodCoefficient_off_branches b p _ (P.avoids_branches t ht)]
      simp [periodVelocityPolynomial]
    change deriv P.base t * (periodCoefficient b p (P.base t) (0,-1) / P.lift t) =
      deriv P.base t * (1 / P.lift t)
    rw [hC]
  | append P Q hP hQ => exact congrArg₂ (· + ·) hP hQ
  | reverse P hP => exact congrArg Neg.neg hP

/-- A nonempty open set of period ratios on the certified slice uses the
same six initial words. At each realized parameter their continued compact
classes are the pushforwards from the marked unbranched curve. -/
theorem exists_certified_open_ratios_from_marked_compactPathWords (b : CoverType)
    (restriction : PeriodBranchRestriction := none) :
    ∃ (a : Fin 3 → ℂ) (lambdaValue : ℂ) (x : Fin 5 → ℂ)
      (W : Fin 6 → ClosedPeriodWord b (fixedBranchSlice a lambdaValue x).points)
      (U : Set (Fin 5 → ℂ)),
      Function.Injective (fixedBranchSlice a lambdaValue x).points ∧
      IsOpen U ∧ U.Nonempty ∧ ∀ y ∈ U, ∃ e : Fin 5 → ℂ,
        let p := (fixedBranchSlice a lambdaValue x).points
        let t := fixedBranchSlice a lambdaValue (x + e)
        ∃ hp : Function.Injective t.points,
          restriction.certifies t ∧
          cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) =
            range (movingSectionAmbientPoint t.rows t.gamma) ∧
          ∃ (H : unbranchedCover b p ≃ₜ unbranchedCover b t.points)
            (V : Fin 6 → ClosedPeriodWord b t.points),
            (∀ ζ (hζ : ζ^b.coverDegree = 1) z,
              H (rotateCoverPoint b p ζ hζ z) = rotateCoverPoint b t.points ζ hζ (H z)) ∧
            (V 0).2.integralOne ≠ 0 ∧
            normalizedPeriodRatios (fun (_ : Fin 5 → ℂ) i => (V i).2.integralOne) 0 = y ∧
            ∀ i,
              let j := unbranchedPeriodInclusion b t.points hp
              (V i).singularClass (R := ℚ) j = singularHomologyPushforward (R := ℚ)
                ((TopCat.isoOfHomeo H).hom ≫ j) 1 ((W i).singularClass (R := ℚ) (𝟙 _)) := by
  obtain ⟨a,lambdaValue,x,W,K,δ,u,hp₀,hK,hAvoid,hSupport,hδ,hu,hOne,hRoot,_,_,hOpen⟩ :=
    exists_certified_fixedBranchSlice_open_path_ratios_restrict_with_polynomial b
      restriction.polynomial restriction.polynomial_ne_zero
  let p := (fixedBranchSlice a lambdaValue x).points
  let P (e : Fin 5 → ℂ) := (fixedBranchSlice a lambdaValue (x + e)).points
  have hP₀ : P 0 = p := by simp [P,p]
  have hP : ContinuousAt P 0 := by
    rw [show P = affineBranchConfiguration p normalizedBranchDirection by
      funext e; exact (affineBranchConfiguration_normalized_eq_fromSlice a x e).symm]
    exact continuousAt_pi.mpr (fun i => (affineBranchConfiguration_analytic p _ _ i).continuousAt)
  have hEventually := eventually_branchCoverMarking_with_charts b p hp₀ P hP hP₀ K hK hAvoid δ hδ
    u hu hOne (fun e he t ht => (hRoot e he t ht).2)
  obtain ⟨r,hr,hMark⟩ := Metric.eventually_nhds_iff.mp hEventually
  obtain ⟨U,hU,hCenter,hImage⟩ := hOpen (Metric.ball 0 r) Metric.isOpen_ball (Metric.mem_ball_self hr)
  refine ⟨a,lambdaValue,x,W,U,hp₀,hU,⟨_,hCenter⟩,?_⟩
  intro y hy
  obtain ⟨e,he,hRatio,hNonzero,hp,hCert,hJac,hExtra⟩ := hImage y hy
  obtain ⟨Φ,v,H,hAgree,hH,hDeck,_,_⟩ := hMark (Metric.mem_ball.mp he.2)
  have hCont : ContinuousOn (fun t => u (e,t)) K :=
    hu.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨he.1,ht⟩)
  have hEq (z : unbranchedCover b p) (hz : z.val.1 ∈ K) :
      (H z).val = (z.val.1,u (e,z.val.1)*z.val.2) := by
    rw [hH,(hAgree _ hz).1,(hAgree _ hz).2]
  let V (i : Fin 6) := (W i).movedByMarking H (fun t => u (e,t)) hCont
    (hRoot e he.1) hEq (hSupport i).2
  let F := fun e i => (W i).2.transportedPeriod (fun z t => u (z,t)) e
  have hV (i : Fin 6) : (V i).2.integralOne = F e i :=
    (periodLinearMap_first_eq_integralOne (V i).2).symm.trans
      ((W i).movedByMarking_period H (fun t => u (e,t)) hCont (hRoot e he.1) hEq (hSupport i).2
        (fun e t => u (e,t)) e (fun _ _ => rfl))
  refine ⟨e,hp,restriction.certifies_of_eval _ hCert hExtra,hJac,H,V,hDeck,?_,?_,?_⟩
  · rwa [hV]
  · funext i
    simpa only [normalizedPeriodRatios,hV] using congrFun hRatio i
  · intro i
    exact (W i).movedByMarking_rationalCompactClass H (fun t => u (e,t)) hCont (hRoot e he.1) hEq
      (hSupport i).2 hp

#print axioms exists_certified_open_ratios_from_marked_compactPathWords

end

end MumfordUpstream.CubicAmbientTopology
