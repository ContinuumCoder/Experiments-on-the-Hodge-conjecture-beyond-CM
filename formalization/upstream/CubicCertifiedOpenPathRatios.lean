import MumfordUpstream.CubicPeriodBranchSlice
import Mumford.CyclicPeriodOpenPathRatios
import Mumford.CyclicPeriodClosedWordGeometry

/-! The actual finite-word periods have an open image on the same
fixed-three slice with the exact projective Jacobian and Newton certificates. -/

namespace MumfordUpstream.CubicAmbientTopology

open MvPolynomial Set
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CyclicPeriodField

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private theorem sliceEval_continuous (d : MvPolynomial (Fin 5) ℂ) :
    Continuous (fun e : Fin 5 → ℂ => eval e d) := by
  induction d using MvPolynomial.induction_on with
  | C c => simpa only [eval_C] using (continuous_const : Continuous (fun _ : Fin 5 → ℂ => c))
  | add p q hp hq => simpa only [map_add,Pi.add_def] using hp.add hq
  | mul_X p i hp => simpa only [map_mul,eval_X,Pi.mul_def] using hp.mul (continuous_apply i)

/-- One and the same good branch slice admits an open image of actual
closed-path period ratios inside any prescribed neighborhood of its center. -/
theorem exists_certified_fixedBranchSlice_open_path_ratios_restrict_with_polynomial
    (b : CoverType) (extra : MvPolynomial CubicBranchParameterIndex ℂ) (hextra : extra ≠ 0) :
    ∃ (a : Fin 3 → ℂ) (lambdaValue : ℂ) (x : Fin 5 → ℂ),
    ∃ (W : Fin 6 → ClosedPeriodWord b (fixedBranchSlice a lambdaValue x).points)
      (K : Set ℂ) (δ : ℝ) (u : (Fin 5 → ℂ) × ℂ → ℂ),
      let p := (fixedBranchSlice a lambdaValue x).points
      let F := fun e i => (W i).2.transportedPeriod (fun z t => u (z,t)) e
      Function.Injective p ∧ IsCompact K ∧ K ⊆ (range p)ᶜ ∧
      (∀ i, (W i).1.val.1 ∈ K ∧ (W i).2.baseSupport ⊆ K) ∧ 0 < δ ∧
      ContinuousOn u (Metric.ball (0 : Fin 5 → ℂ) δ ×ˢ K) ∧ (∀ t ∈ K, u (0,t) = 1) ∧
      (∀ e ∈ Metric.ball (0 : Fin 5 → ℂ) δ, ∀ t ∈ K, u (e,t) ≠ 0 ∧
        u (e,t)^b.coverDegree * (coverBranchPolynomial b p).eval t =
          (coverBranchPolynomial b (fixedBranchSlice a lambdaValue (x+e)).points).eval t) ∧
      (∀ e ∈ Metric.ball (0 : Fin 5 → ℂ) δ, ∀ i : Fin 6,
        ∃ z : unbranchedCover b (fixedBranchSlice a lambdaValue (x+e)).points,
          GeometricCoverPeriodChain (fun _ => 1) z z (F e i)) ∧
      F 0 0 ≠ 0 ∧ ∀ D : Set (Fin 5 → ℂ), IsOpen D → 0 ∈ D →
        ∃ U : Set (Fin 5 → ℂ), IsOpen U ∧ normalizedPeriodRatios F 0 ∈ U ∧
        ∀ y ∈ U, ∃ e ∈ Metric.ball (0 : Fin 5 → ℂ) δ ∩ D,
          let t := fixedBranchSlice a lambdaValue (x+e)
          normalizedPeriodRatios F e = y ∧ F e 0 ≠ 0 ∧ Function.Injective t.points ∧ t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
            cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) = range (movingSectionAmbientPoint t.rows t.gamma) ∧
            eval t extra ≠ 0 := by
  obtain ⟨a,lambdaValue,d,x,hx,hgood⟩ := exists_fixedBranchSlice_principalOpen_with_polynomial extra hextra
  let p := (fixedBranchSlice a lambdaValue x).points
  have hp : Function.Injective p := (hgood x hx).1
  obtain ⟨W,K,δ,u,hK,hAvoid,hSupport,hδ,hu,hOne,hRoot,hFirst,hOpen⟩ := exists_open_period_ratios_from_closed_paths b p hp
  let V : Set (Fin 5 → ℂ) := {e | eval (x+e) d ≠ 0}
  have hV : IsOpen V := isOpen_ne_fun ((sliceEval_continuous d).comp (continuous_const.add continuous_id)) continuous_const
  have hV₀ : (0 : Fin 5 → ℂ) ∈ V := by simpa [V] using hx
  have hRoot' (e : Fin 5 → ℂ) (he : e ∈ Metric.ball 0 δ) (t : ℂ) (ht : t ∈ K) :
      u (e,t) ≠ 0 ∧ u (e,t)^b.coverDegree * (coverBranchPolynomial b p).eval t =
        (coverBranchPolynomial b (fixedBranchSlice a lambdaValue (x+e)).points).eval t := by
    have h := hRoot e he t ht
    rw [show p = fromSlice a x from rfl,affineBranchConfiguration_normalized_eq_fromSlice] at h
    exact h
  refine ⟨a,lambdaValue,x,W,K,δ,u,hp,hK,hAvoid,hSupport,hδ,hu,hOne,hRoot',?_,hFirst,?_⟩
  · intro e he i
    have hu' : ContinuousOn (fun t => u (e,t)) K :=
      hu.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨he,ht⟩)
    exact ⟨_,(W i).transportedPeriod_is_genuine (hSupport i).2 (hSupport i).1
      (fun z t => u (z,t)) e hu' (hRoot' e he)⟩
  · intro D hD hD₀
    obtain ⟨U,hU,hCenter,hImage⟩ := hOpen (V ∩ D) (hV.inter hD) ⟨hV₀,hD₀⟩
    refine ⟨U,hU,hCenter,?_⟩
    intro y hy
    obtain ⟨e,⟨⟨⟨he,heD⟩,hBall⟩,hNonzero⟩,rfl⟩ := hImage hy
    obtain ⟨hinj,hcert,hJ,hExtra⟩ := hgood (x+e) he
    exact ⟨e,⟨hBall,heD⟩,rfl,hNonzero,hinj,hcert,hJ,hExtra⟩

theorem exists_certified_fixedBranchSlice_open_path_ratios_restrict (b : CoverType) :
    ∃ (a : Fin 3 → ℂ) (lambdaValue : ℂ) (x : Fin 5 → ℂ),
    ∃ (W : Fin 6 → ClosedPeriodWord b (fixedBranchSlice a lambdaValue x).points)
      (K : Set ℂ) (δ : ℝ) (u : (Fin 5 → ℂ) × ℂ → ℂ),
      let p := (fixedBranchSlice a lambdaValue x).points
      let F := fun e i => (W i).2.transportedPeriod (fun z t => u (z,t)) e
      Function.Injective p ∧ IsCompact K ∧ K ⊆ (range p)ᶜ ∧
      (∀ i, (W i).1.val.1 ∈ K ∧ (W i).2.baseSupport ⊆ K) ∧ 0 < δ ∧
      ContinuousOn u (Metric.ball (0 : Fin 5 → ℂ) δ ×ˢ K) ∧ (∀ t ∈ K, u (0,t) = 1) ∧
      (∀ e ∈ Metric.ball (0 : Fin 5 → ℂ) δ, ∀ t ∈ K, u (e,t) ≠ 0 ∧
        u (e,t)^b.coverDegree * (coverBranchPolynomial b p).eval t =
          (coverBranchPolynomial b (fixedBranchSlice a lambdaValue (x+e)).points).eval t) ∧
      (∀ e ∈ Metric.ball (0 : Fin 5 → ℂ) δ, ∀ i : Fin 6,
        ∃ z : unbranchedCover b (fixedBranchSlice a lambdaValue (x+e)).points,
          GeometricCoverPeriodChain (fun _ => 1) z z (F e i)) ∧
      F 0 0 ≠ 0 ∧ ∀ D : Set (Fin 5 → ℂ), IsOpen D → 0 ∈ D →
        ∃ U : Set (Fin 5 → ℂ), IsOpen U ∧ normalizedPeriodRatios F 0 ∈ U ∧
        ∀ y ∈ U, ∃ e ∈ Metric.ball (0 : Fin 5 → ℂ) δ ∩ D,
          let t := fixedBranchSlice a lambdaValue (x+e)
          normalizedPeriodRatios F e = y ∧ F e 0 ≠ 0 ∧ Function.Injective t.points ∧
            t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
            cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) = range (movingSectionAmbientPoint t.rows t.gamma) := by
  obtain ⟨a,l,x,W,K,δ,u,hp,hK,hAvoid,hSupport,hδ,hu,hOne,hRoot,hPaths,hFirst,hOpen⟩ :=
    exists_certified_fixedBranchSlice_open_path_ratios_restrict_with_polynomial b 1 one_ne_zero
  refine ⟨a,l,x,W,K,δ,u,hp,hK,hAvoid,hSupport,hδ,hu,hOne,hRoot,hPaths,hFirst,?_⟩
  intro D hD hD₀
  obtain ⟨U,hU,hCenter,hImage⟩ := hOpen D hD hD₀
  refine ⟨U,hU,hCenter,?_⟩
  intro y hy
  obtain ⟨e,he,hRatio,h₀,hInjective,hCertified,hJac,_⟩ := hImage y hy
  exact ⟨e,he,hRatio,h₀,hInjective,hCertified,hJac⟩

/-- One and the same good branch slice admits an open image of actual
closed-path period ratios for either cyclic covering. -/
theorem exists_certified_fixedBranchSlice_open_path_ratios (b : CoverType) :
    ∃ (a : Fin 3 → ℂ) (lambdaValue : ℂ) (x : Fin 5 → ℂ),
    ∃ (W : Fin 6 → ClosedPeriodWord b (fixedBranchSlice a lambdaValue x).points)
      (K : Set ℂ) (δ : ℝ) (u : (Fin 5 → ℂ) × ℂ → ℂ),
      let p := (fixedBranchSlice a lambdaValue x).points
      let F := fun e i => (W i).2.transportedPeriod (fun z t => u (z,t)) e
      IsCompact K ∧ K ⊆ (range p)ᶜ ∧ (∀ i, (W i).1.val.1 ∈ K ∧ (W i).2.baseSupport ⊆ K) ∧ 0 < δ ∧
      ContinuousOn u (Metric.ball (0 : Fin 5 → ℂ) δ ×ˢ K) ∧ (∀ t ∈ K, u (0,t) = 1) ∧
      (∀ e ∈ Metric.ball (0 : Fin 5 → ℂ) δ, ∀ t ∈ K, u (e,t) ≠ 0 ∧
        u (e,t)^b.coverDegree * (coverBranchPolynomial b p).eval t =
          (coverBranchPolynomial b (fixedBranchSlice a lambdaValue (x+e)).points).eval t) ∧
      (∀ e ∈ Metric.ball (0 : Fin 5 → ℂ) δ, ∀ i : Fin 6,
        ∃ z : unbranchedCover b (fixedBranchSlice a lambdaValue (x+e)).points,
          GeometricCoverPeriodChain (fun _ => 1) z z (F e i)) ∧
      F 0 0 ≠ 0 ∧ ∃ U : Set (Fin 5 → ℂ), IsOpen U ∧ normalizedPeriodRatios F 0 ∈ U ∧
        ∀ y ∈ U, ∃ e ∈ Metric.ball (0 : Fin 5 → ℂ) δ,
          let t := fixedBranchSlice a lambdaValue (x+e)
          normalizedPeriodRatios F e = y ∧ F e 0 ≠ 0 ∧ Function.Injective t.points ∧ t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
            cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) = range (movingSectionAmbientPoint t.rows t.gamma) := by
  obtain ⟨a,lambdaValue,x,W,K,δ,u,_,hK,hAvoid,hSupport,hδ,hu,hOne,hRoot,hGeom,hFirst,hOpen⟩ :=
    exists_certified_fixedBranchSlice_open_path_ratios_restrict b
  refine ⟨a,lambdaValue,x,W,K,δ,u,hK,hAvoid,hSupport,hδ,hu,hOne,hRoot,hGeom,hFirst,?_⟩
  simpa only [inter_univ] using hOpen univ isOpen_univ (mem_univ 0)

#print axioms exists_certified_fixedBranchSlice_open_path_ratios_restrict_with_polynomial
#print axioms exists_certified_fixedBranchSlice_open_path_ratios

end

end MumfordUpstream.CubicAmbientTopology
