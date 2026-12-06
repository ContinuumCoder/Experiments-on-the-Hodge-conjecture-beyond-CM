import MumfordUpstream.HorizontalChartTangent
import MumfordUpstream.RelativeNewtonTrajectory
import MumfordUpstream.AutonomousFlowRestriction

/-! At every unmarked point of a controlled Newton chart the
constructed horizontal vector is tangent to the actual total space. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set Function Filter MvPolynomial
open Mumford.Cubic
open scoped Topology Manifold

noncomputable section

variable {ι F H M : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [ChartedSpace H M]
private abbrev E (ι : Type*) := ℂ × (ι → ℂ)

set_option maxHeartbeats 2800000 in
theorem newtonChartHorizontalTangent
    (P : MvPolynomial ι (Polynomial ℂ)) (c : OpenPartialHomeomorph (E ι) M) (Y : Set M)
    (b : M → ℂ) (θ : ℂ) {W : Set (E ι)} (hW : IsOpen W) (hWs : W ⊆ c.source)
    (hG : ∀ z ∈ W, (z : E ι).2 ≠ 0 → relativeNewtonFibreGradient P z ≠ 0)
    (hc : ContMDiffOn 𝓘(ℝ,E ι) I 1 c c.source)
    {z : E ι} (hz : z ∈ W) (hN : z.2 ≠ 0) (hZ : c z ∈ Y)
    (hb : MDifferentiableAt I 𝓘(ℝ,ℂ) b (c z)) (hB : ∀ z ∈ c.source, b (c z) = z.1)
    (hY : ∀ z ∈ c.source, c z ∈ Y ↔ parameterPolynomialEquation P z = 0) :
    let v (z : E ι) := (θ,relativeNewtonHorizontalFibreVector P θ z)
    chartVectorFieldPushforward (I := I) c v (c z) ∈ tangentOfVanishingIdeal (I := I) Y (c z) ∧
      mfderiv I 𝓘(ℝ,ℂ) b (c z) (chartVectorFieldPushforward c v (c z)) = θ := by
  let v (z : E ι) := (θ,relativeNewtonHorizontalFibreVector P θ z)
  have hv : ContDiffAt ℝ 1 v z := contDiffAt_const.prodMk
    (relativeNewtonHorizontalFibreVector_contDiffAt P θ z (hG z hz hN))
  let U := W ∩ {x : E ι | x.2 ≠ 0}
  have hU : IsOpen U := hW.inter ((isClosed_singleton.preimage continuous_snd).isOpen_compl)
  obtain ⟨V,hV,hzV,T,hT,Φ,hΦ,hInit,hFlow⟩ :=
    autonomousLocalFlow_continuous_restricted v hv hU ⟨hz,hN⟩
  let x : V := ⟨z,hzV⟩
  let γ := Φ x
  have hγ₀ : γ 0 = z := hInit x
  have h0 : (0 : ℝ) ∈ Ioo (-T) T := ⟨by linarith,hT⟩
  have hG' (t : ℝ) (ht : t ∈ Ioo (-T) T) : relativeNewtonFibreGradient P (γ t) ≠ 0 :=
    hG _ (hFlow x t ht).1.1 (hFlow x t ht).1.2
  have hEq := relativeNewton_trajectory_preserves_equation P θ γ h0 (fun t ht => (hFlow x t ht).2) hG'
  have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), c (γ t) ∈ Y := by
    filter_upwards [isOpen_Ioo.mem_nhds h0] with t ht
    exact (hY _ (hWs (hFlow x t ht).1.1)).mpr
      ((hEq t ht).2.trans (hγ₀.symm ▸ (hY z (hWs hz)).mp hZ))
  have hz₀ : γ 0 ∈ c.source := hγ₀.symm ▸ hWs hz
  have hb₀ : MDifferentiableAt I 𝓘(ℝ,ℂ) b (c (γ 0)) := by rwa [hγ₀]
  have hu := horizontalChartTangent_of_curve c Y b (ContinuousLinearMap.fst ℝ ℂ (ι → ℂ))
    v θ γ 0 hc hz₀ hb₀ hB rfl (hFlow x 0 h0).2 hNear
  let T' (u : E ι) : Prop :=
    chartVectorFieldPushforward (I := I) c v (c u) ∈ tangentOfVanishingIdeal (I := I) Y (c u) ∧
      mfderiv I 𝓘(ℝ,ℂ) b (c u) (chartVectorFieldPushforward c v (c u)) = θ
  exact Eq.mp (congrArg T' hγ₀) (show T' (γ 0) from hu)

#print axioms newtonChartHorizontalTangent

end
end MumfordUpstream.CubicAmbientTopology
