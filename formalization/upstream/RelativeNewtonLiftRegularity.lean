import MumfordUpstream.RelativeNewtonHorizontalLift

/-! A controlled Newton lift extends continuously across the marked
section and is smooth off it. -/

namespace MumfordUpstream.CubicAmbientTopology

open Filter Set MvPolynomial Mumford.Cubic
open scoped Topology ContDiff

noncomputable section
set_option maxHeartbeats 2600000

variable {ι : Type*} [Fintype ι]

theorem relativeNewtonHorizontalFibreVector_zero
    (P : MvPolynomial ι (Polynomial ℂ)) {S : Set ℂ} (h : ConvenientFixedNewtonFamily S P)
    {b : ℂ} (hb : b ∈ S) (θ : ℂ) :
    relativeNewtonHorizontalFibreVector P θ (b,0) = 0 := by
  obtain ⟨m,hm⟩ := h
  have h0 := (mem_of_mem_nhds (hm b hb).2.2.2).mpr (rfl : (0 : ι → ℂ) = 0)
  have hg : relativeNewtonFibreGradient P (b,0) = 0 := funext h0
  funext i
  simp [relativeNewtonHorizontalFibreVector,hermitianNormalLift,hg]

/-- The lift is continuous at a point of the marked section in the
total space over the parameter open. -/
theorem relativeNewtonHorizontalFibreVector_continuousWithinAt_section
    (P : MvPolynomial ι (Polynomial ℂ)) {S : Set ℂ} (hS : IsOpen S)
    (h : ConvenientFixedNewtonFamily S P) {c : ℂ} (hc : c ∈ S) (θ : ℂ) :
    ContinuousWithinAt (relativeNewtonHorizontalFibreVector P θ)
      (Prod.fst ⁻¹' S) (c,0) := by
  obtain ⟨r,B,hr,hB,hBound⟩ := relativeNewton_horizontalVector_bound P hS h hc
  change Tendsto (relativeNewtonHorizontalFibreVector P θ)
    (𝓝[Prod.fst ⁻¹' S] (c,0)) (𝓝 (relativeNewtonHorizontalFibreVector P θ (c,0)))
  rw [relativeNewtonHorizontalFibreVector_zero P h hc]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun z : ℂ × (ι → ℂ) => B * ‖θ‖ * ‖z.2‖)
      (𝓝[Prod.fst ⁻¹' S] (c,0)) (𝓝 0) := by
    have hy : ContinuousWithinAt (fun z : ℂ × (ι → ℂ) => ‖z.2‖)
        (Prod.fst ⁻¹' S) (c,0) := continuous_snd.norm.continuousAt.continuousWithinAt
    have h := hy.tendsto.const_mul (B * ‖θ‖)
    simpa only [norm_zero,mul_zero] using h
  have hn : ∀ᶠ z : ℂ × (ι → ℂ) in 𝓝[Prod.fst ⁻¹' S] (c,0), ‖z.1 - c‖ + ‖z.2‖ < r := by
    have hcont : Continuous (fun z : ℂ × (ι → ℂ) => ‖z.1 - c‖ + ‖z.2‖) :=
      (continuous_fst.sub continuous_const).norm.add continuous_snd.norm
    exact nhdsWithin_le_nhds (hcont.continuousAt.eventually
      (Iio_mem_nhds (show ‖c - c‖ + ‖(0 : ι → ℂ)‖ < r by simpa)))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  have hMem : ∀ᶠ z : ℂ × (ι → ℂ) in 𝓝[Prod.fst ⁻¹' S] (c,0), z.1 ∈ S := self_mem_nhdsWithin
  filter_upwards [hn,hMem] with z hz hZ
  by_cases h0 : z.2 = 0
  · have he : z = (z.1,0) := Prod.ext rfl h0
    rw [he,relativeNewtonHorizontalFibreVector_zero P h hZ,norm_zero]
    positivity
  · exact (hBound z.1 z.2 hZ hz h0 θ).2

private theorem relativeNewtonFibreGradient_contDiff
    (P : MvPolynomial ι (Polynomial ℂ)) (i : ι) :
    ContDiff ℝ 1 (fun z => relativeNewtonFibreGradient P z i) := by
  change ContDiff ℝ 1 (fun z : ℂ × (ι → ℂ) => eval z.2 (pderiv i (P.map (Polynomial.evalRingHom z.1))))
  simp_rw [pderiv_map]
  exact (parameterPolynomialEquation_contDiff (pderiv i P)).restrict_scalars ℝ

private theorem relativeNewtonBasePartial_contDiff (P : MvPolynomial ι (Polynomial ℂ)) :
    ContDiff ℂ 1 (relativeNewtonBasePartial P) := by
  classical
  change ContDiff ℂ 1 (fun z : ℂ × (ι → ℂ) => ∑ a ∈ P.support,
    (P.coeff a).derivative.eval z.1 * monomialValue z.2 a)
  apply ContDiff.sum
  intro a _
  have hP : ContDiff ℂ 1 (fun z : ℂ × (ι → ℂ) => (P.coeff a).derivative.eval z.1) := by
    have hx := parameterPolynomialEquation_contDiff
      (C (P.coeff a).derivative : MvPolynomial ι (Polynomial ℂ))
    rw [show parameterPolynomialEquation (C (P.coeff a).derivative : MvPolynomial ι (Polynomial ℂ)) =
        (fun z : ℂ × (ι → ℂ) => (P.coeff a).derivative.eval z.1) from
        funext fun z => by simp [parameterPolynomialEquation]] at hx
    exact hx
  apply hP.mul
  have hProd (s : Finset ι) : ContDiff ℂ 1 (fun z : ℂ × (ι → ℂ) => ∏ i ∈ s, z.2 i ^ a i) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using
        (contDiff_const : ContDiff ℂ 1 (fun _ : ℂ × (ι → ℂ) => (1 : ℂ)))
    | insert i s hi hs =>
      have he : ContDiff ℂ 1 (fun z : ℂ × (ι → ℂ) => z.2 i ^ a i) :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).contDiff.comp contDiff_snd).pow (a i)
      simpa only [Finset.prod_insert hi] using he.mul hs
  exact hProd Finset.univ

/-- Away from a zero of the fibre gradient the real lift is continuously
differentiable, as required for local existence and uniqueness of flows. -/
theorem relativeNewtonHorizontalFibreVector_contDiffAt
    (P : MvPolynomial ι (Polynomial ℂ)) (θ : ℂ) (z : ℂ × (ι → ℂ))
    (hg : relativeNewtonFibreGradient P z ≠ 0) :
    ContDiffAt ℝ 1 (relativeNewtonHorizontalFibreVector P θ) z := by
  classical
  let g := relativeNewtonFibreGradient P
  let A (x : ℂ × (ι → ℂ)) : ℂ := ∑ i, g x i * star (g x i)
  have hA (x : ℂ × (ι → ℂ)) : A x = ((∑ i, ‖g x i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl (fun i _ => (Complex.mul_conj' (g x i)).trans (Complex.ofReal_pow _ _).symm)
  have hG (i : ι) : ContDiff ℝ 1 (fun x => g x i) := relativeNewtonFibreGradient_contDiff P i
  have hConj (i : ι) : ContDiff ℝ 1 (fun x => star (g x i)) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp (hG i)
  have hDen : ContDiff ℝ 1 A := ContDiff.sum fun i _ => (hG i).mul (hConj i)
  have hAz : A z ≠ 0 := by
    obtain ⟨i,hi⟩ : ∃ i, g z i ≠ 0 := by
      by_contra h
      push Not at h
      exact hg (funext h)
    have hpos : 0 < ‖g z i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi)
    rw [hA]
    exact Complex.ofReal_ne_zero.mpr ((hpos.trans_le
      (Finset.single_le_sum (f := fun j => ‖g z j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))).ne')
  have hNum : ContDiff ℝ 1 (fun z => -(θ * relativeNewtonBasePartial P z)) :=
    (contDiff_const.mul ((relativeNewtonBasePartial_contDiff P).restrict_scalars ℝ)).neg
  have hScal : ContDiffAt ℝ 1 (fun z => -(θ * relativeNewtonBasePartial P z) / A z) z := by
    simpa only [div_eq_mul_inv,Pi.inv_apply] using hNum.contDiffAt.mul (hDen.contDiffAt.inv hAz)
  apply contDiffAt_pi.2
  intro i
  change ContDiffAt ℝ 1 (fun x => (-(θ * relativeNewtonBasePartial P x) /
    ((∑ j, ‖g x j‖ ^ 2 : ℝ) : ℂ)) * star (g x i)) z
  simp_rw [← hA]
  exact hScal.mul (hConj i).contDiffAt

#print axioms relativeNewtonHorizontalFibreVector_zero
#print axioms relativeNewtonHorizontalFibreVector_continuousWithinAt_section
#print axioms relativeNewtonHorizontalFibreVector_contDiffAt

end
end MumfordUpstream.CubicAmbientTopology
