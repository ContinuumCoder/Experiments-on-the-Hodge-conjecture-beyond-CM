import MumfordUpstream.CubicWeightedPoleChart
import Mathlib.Topology.Compactness.Compact

/-! A compact family of face points disjoint from the initial equation
has a single punctured radial neighbourhood in the actual complement. -/

namespace MumfordUpstream.CubicWeightedPoleChart

open Filter Metric Polynomial Set Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem weightedChartQuotient_continuous {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (m : ℕ) (F : MvPolynomial ι ℂ) :
    Continuous (fun x : (ι → ℂ) × ℂ => (weightedChartQuotient w m x.1 F).eval x.2) := by
  simp only [weightedChartQuotient, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  exact continuous_finsetSum _ (fun d _ => (continuous_snd.pow _).mul
    (continuous_const.mul (continuous_finsetProd _ (fun i _ =>
      ((continuous_apply i).comp continuous_fst).pow (d i)))))

private theorem exists_uniform_nonzero {Y : Type*} [TopologicalSpace Y]
    (A : Set Y) (hA : IsCompact A) (g : Y × ℂ → ℂ) (hg : Continuous g)
    (hZero : ∀ y ∈ A, g (y, 0) ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ y ∈ A, ∀ s : ℂ, ‖s‖ < R → g (y, s) ≠ 0 := by
  let S : Set (Y × ℂ) := {x | g x ≠ 0}
  have hS : IsOpen S := (isOpen_ne (x := (0 : ℂ))).preimage hg
  have hN : S ∈ (𝓝ˢ A) ×ˢ 𝓝 (0 : ℂ) := hA.mem_nhdsSet_prod_of_forall
    (fun v hv' => by rw [← nhds_prod_eq]; exact hS.mem_nhds (show (v, (0 : ℂ)) ∈ S from hZero v hv'))
  obtain ⟨U,hU,V,hV,hProd⟩ := Filter.mem_prod_iff.mp hN
  obtain ⟨R,hR,hBall⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨R,hR,fun v hv' s hsR => ?_⟩
  have hU' := subset_of_mem_nhdsSet hU
  have hV' : s ∈ V := hBall (mem_ball_zero_iff.mpr hsR)
  have hPair : (v,s) ∈ U ×ˢ V := ⟨hU' hv',hV'⟩
  exact hProd hPair

private theorem eval_radial_substitution {ι : Type*} (w : ι → ℕ) (F : MvPolynomial ι ℂ)
    (v : ι → ℂ) (s : ℂ) :
    (F.eval₂ C (fun i => X ^ w i * C (v i))).eval s = MvPolynomial.eval (fun i => s ^ w i * v i) F := by
  let r := (Polynomial.evalRingHom s).comp
    (MvPolynomial.eval₂Hom C (fun i : ι => X ^ w i * C (v i)))
  have h : r = MvPolynomial.eval (fun i => s ^ w i * v i) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [r]
    · intro i
      simpa [r, MvPolynomial.eval₂Hom_X'] using mul_comm (v i) (s ^ w i)
  exact DFunLike.congr_fun h F

/-- The radii can be chosen uniformly on each prescribed compact family.
In particular an entire compact torus in the face complement lifts
to a radial family in the original polynomial complement. -/
theorem exists_uniform_punctured_weightedChart {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (m : ℕ) (F : MvPolynomial ι ℂ)
    (hMin : ∀ d ∈ F.support, m ≤ Finsupp.weight w d)
    (A : Set (ι → ℂ)) (hA : IsCompact A)
    (hFace : ∀ v ∈ A,
      MvPolynomial.eval v (MvPolynomial.weightedHomogeneousComponent w m F) ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ v ∈ A, ∀ s : ℂ, s ≠ 0 → ‖s‖ < R →
      MvPolynomial.eval (fun i => s ^ w i * v i) F ≠ 0 := by
  let g : (ι → ℂ) × ℂ → ℂ := fun p => (weightedChartQuotient w m p.1 F).eval p.2
  have hg : Continuous g := weightedChartQuotient_continuous w m F
  have hZero (v : ι → ℂ) (h : v ∈ A) : g (v, 0) ≠ 0 := by
    change (weightedChartQuotient w m v F).eval 0 ≠ 0
    rw [(weightedChartQuotient_spec w m v F hMin).2]
    exact hFace v h
  obtain ⟨R, hR, h⟩ := exists_uniform_nonzero A hA g hg hZero
  refine ⟨R, hR, fun v hv s hs hsR => ?_⟩
  have hEq := congrArg (Polynomial.eval s) (weightedChartQuotient_spec w m v F hMin).1
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hEq
  rw [← eval_radial_substitution w F v s, hEq]
  exact mul_ne_zero (pow_ne_zero _ hs) (h v hv s hsR)

#print axioms exists_uniform_punctured_weightedChart

end

end MumfordUpstream.CubicWeightedPoleChart
