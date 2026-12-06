import MumfordUpstream.RelativeNewtonParameterDerivative
import MumfordUpstream.RelativeNewtonTotalSupport
import MumfordUpstream.NewtonRowNormBounds

/-! A sequence of secants with a positive lower angular defect
contradicts the common Newton face of the equation and gradient. -/

namespace MumfordUpstream.CubicAmbientTopology

open MvPolynomial Mumford.Cubic Filter Set
open scoped Topology

noncomputable section
set_option maxHeartbeats 3000000

variable {ι : Type*} [Fintype ι]

private abbrev pScale (P : MvPolynomial ι (Polynomial ℂ)) (x : ι → ℂ) :=
  monomialScale (parameterSupport P) x

theorem parameterSupport_scale_pos (P : MvPolynomial ι (Polynomial ℂ)) {S : Set ℂ} {b : ℂ}
    (hb : b ∈ S) (h : ConvenientFixedNewtonFamily S P) {x : ι → ℂ} (hx : x ≠ 0) :
    0 < pScale P x := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  obtain ⟨m,hm⟩ := h
  obtain ⟨k,_,hk⟩ := (hm b hb).2.1 i
  have hmem := specialize_support_le P b hk
  have hpos : 0 < ‖monomialValue x (Finsupp.single i k)‖ := by
    rw [monomialValue,Finset.prod_eq_single i]
    · simpa using pow_pos (norm_pos_iff.mpr hi) k
    · intro j _ hj
      simp [Finsupp.single_eq_of_ne hj]
    · simp
  exact hpos.trans_le (Finset.single_le_sum (f := fun a => ‖monomialValue x a‖)
    (fun _ _ => norm_nonneg _) hmem)

private theorem normalizedRowBounds
    (P : MvPolynomial ι (Polynomial ℂ)) (b : ℂ) (bₙ : ℕ → ℂ) (hb : Tendsto bₙ atTop (𝓝 b))
    (x : ℕ → ι → ℂ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      (∀ᶠ n in atTop, ‖∑ a ∈ P.support, (P.coeff a).derivative.eval (bₙ n) * monomialValue (x n) a‖ ≤
        A * pScale P (x n)) ∧
      (∀ᶠ n in atTop, ‖∑ i, x n i * eval (x n) (pderiv i (P.map (Polynomial.evalRingHom (bₙ n))))‖ ≤
        B * pScale P (x n)) := by
  classical
  let S := parameterSupport P
  obtain ⟨A,hA,hA'⟩ := eventually_newtonRow_norm_le S (fun n a => (P.coeff a).derivative.eval (bₙ n))
    (fun a => (P.coeff a).derivative.eval b) (fun a => ((P.coeff a).derivative.continuous.tendsto b).comp hb) x
  let coeff (n : ℕ) (a : ι →₀ ℕ) : ℂ := (P.coeff a).eval (bₙ n)
  let degree (a : ι →₀ ℕ) : ℂ := ∑ i, (a i : ℂ)
  obtain ⟨B,hB,hB'⟩ := eventually_newtonRow_norm_le S (fun n a => degree a * coeff n a)
    (fun a => degree a * (P.coeff a).eval b)
    (fun a => (((P.coeff a).continuous.tendsto b).comp hb).const_mul (degree a)) x
  refine ⟨A,B,hA,hB,?_,?_⟩
  · simpa only [S,parameterSupport_support] using hA'
  · refine hB'.mono fun n h => ?_
    have he : (∑ i, x n i * eval (x n) (pderiv i (P.map (Polynomial.evalRingHom (bₙ n))))) =
        ∑ a ∈ S.support, (degree a * coeff n a) * monomialValue (x n) a := by
      simp only [logPartial_sum_monomialValue S _ (specialize_support_le P (bₙ n)),coeff_map]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      simp [degree,coeff,Finset.sum_mul]
    rwa [he]

/-- On the coordinate torus, a sequence approaching the section
cannot have a secant angle bounded away from zero. The points only need
to satisfy the equation up to an error tending to zero on the monomial scale. -/
theorem no_relativeNewton_bad_secant_sequence [Nonempty ι]
    (P : MvPolynomial ι (Polynomial ℂ)) {S : Set ℂ} (hS : IsOpen S)
    (h : ConvenientFixedNewtonFamily S P) (c : ℂ) (hc : c ∈ S)
    (t u : ℕ → ℂ) (ht : Tendsto t atTop (𝓝 c)) (hu : Tendsto u atTop (𝓝 c))
    (x : ℕ → ι → ℂ) (hx : Tendsto x atTop (𝓝 0)) (hxT : ∀ n i, x n i ≠ 0)
    (hZero : Tendsto (fun n => parameterPolynomialEquation P (t n, x n) / (pScale P (x n) : ℂ)) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε)
    (hBad : ∀ n, let z := (t n,x n); let L := fderiv ℂ (parameterPolynomialEquation P) z;
      ε * (‖L‖ * ‖z - (u n,0)‖) ≤ ‖L (z - (u n,0))‖) : False := by
  classical
  let Q := parameterSupport P
  let f (b : ℂ) := P.map (Polynomial.evalRingHom b)
  let z (n : ℕ) := (t n,x n)
  let L (n : ℕ) := fderiv ℂ (parameterPolynomialEquation P) (z n)
  let v (n : ℕ) := z n - (u n,0)
  let N (n : ℕ) := pScale P (x n)
  let B₀ (n : ℕ) := ∑ a ∈ P.support, (P.coeff a).derivative.eval (t n) * monomialValue (x n) a
  let R (n : ℕ) := ∑ i, x n i * eval (x n) (pderiv i (f (t n)))
  have hSec (n : ℕ) : L n (v n) = (t n - u n) * B₀ n + R n :=
    parameterPolynomial_fderiv_secant P (z n) (u n)
  have hN (n : ℕ) : 0 < N n := by
    let i : ι := Classical.choice inferInstance
    exact parameterSupport_scale_pos P hc h (fun hz => hxT n i (congrFun hz i))
  have hxv (n : ℕ) : ‖x n‖ ≤ ‖v n‖ := by
    change ‖x n‖ ≤ max ‖t n - u n‖ ‖x n - (0 : ι → ℂ)‖
    rw [sub_zero]
    exact le_max_right ‖t n - u n‖ ‖x n‖
  obtain ⟨B₁,B₂,hB₁,hB₂,hB₀,hR⟩ := normalizedRowBounds P c t ht x
  have htu : Tendsto (fun n => t n - u n) atTop (𝓝 0) := by simpa only [sub_self] using ht.sub hu
  have htu' : ∀ᶠ n in atTop, ‖t n - u n‖ ≤ 1 := by
    have ht' := htu.norm
    rw [norm_zero] at ht'
    exact (ht'.eventually (Iio_mem_nhds zero_lt_one)).mono fun _ hb => hb.le
  have hBound : ∀ᶠ n in atTop, ‖L n‖ * ‖x n‖ ≤ ((B₁ + B₂) / ε) * N n := by
    filter_upwards [hB₀,hR,htu'] with n h₀ h₁ h₂
    have hupper : ‖L n (v n)‖ ≤ (B₁ + B₂) * N n := by
      rw [hSec]
      calc
        _ ≤ ‖(t n - u n) * B₀ n‖ + ‖R n‖ := norm_add_le _ _
        _ ≤ ‖B₀ n‖ + ‖R n‖ := by
          rw [norm_mul]
          exact add_le_add (mul_le_of_le_one_left (norm_nonneg (B₀ n)) h₂) le_rfl
        _ ≤ _ := by rw [add_mul]; exact add_le_add h₀ h₁
    calc
      _ ≤ ‖L n (v n)‖ / ε := by
        apply (le_div_iff₀ hε).2
        have hh := (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hxv n) (norm_nonneg (L n))) hε.le).trans (hBad n)
        simpa only [mul_comm _ ε] using hh
      _ ≤ ((B₁ + B₂) * N n) / ε := div_le_div_of_nonneg_right hupper hε.le
      _ = _ := by ring
  have hf (a : ι →₀ ℕ) : Tendsto (fun n => (f (t n)).coeff a) atTop (𝓝 ((f c).coeff a)) :=
    by
      simp only [f,coeff_map]
      change Tendsto (fun n => (P.coeff a).eval (t n)) atTop (𝓝 ((P.coeff a).eval c))
      exact ((P.coeff a).continuous.tendsto c).comp ht
  obtain ⟨φ,i,q,hφ,hq,hRadial,hPartial⟩ := exists_newton_radial_cancellation Q (f c)
    (specialize_support_le P c) (fixedNewton_minimizes_totalSupport P hS hc h)
    (fixedNewton_face_nondegenerate P hc h) (f ∘ t) (fun n => specialize_support_le P (t n)) hf x hx hxT hN
    hZero (fun n => ‖L n‖) ((B₁ + B₂) / ε)
    (fun n i => parameterPolynomial_fibrePartial_le_derivativeNorm P (z n) i) hBound
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hq' := hPartial.norm.eventually (Ioi_mem_nhds (show ‖q‖ / 2 < ‖q‖ by linarith))
  have hRad := hRadial.norm
  rw [norm_zero] at hRad
  have hRad' := hRad.eventually (Iio_mem_nhds (show 0 < ε * ‖q‖ / 8 by positivity))
  have hDiff := (htu.comp hφ.tendsto_atTop).norm
  rw [norm_zero] at hDiff
  have hDiff' := hDiff.eventually (Iio_mem_nhds (show 0 < ε * ‖q‖ / (8 * (B₁ + 1)) by positivity))
  obtain ⟨n,hPart,hRsmall,hGap,hBnd⟩ := (hq'.and (hRad'.and (hDiff'.and
    (hφ.tendsto_atTop.eventually hB₀)))).exists
  let k := φ n
  have hPos : 0 < N k := hN k
  have hP : ‖q‖ / 2 < ‖x k i‖ * ‖eval (x k) (pderiv i (f (t k)))‖ / N k := by
    simpa only [k,Q,f,N,Function.comp_apply,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (hN _).le] using hPart
  have hLow : ‖q‖ / 2 < (‖L k‖ * ‖v k‖) / N k := by
    apply hP.trans_le
    apply div_le_div_of_nonneg_right _ hPos.le
    calc
      _ ≤ ‖x k i‖ * ‖L k‖ := mul_le_mul_of_nonneg_left
        (parameterPolynomial_fibrePartial_le_derivativeNorm P (z k) i) (norm_nonneg _)
      _ ≤ ‖v k‖ * ‖L k‖ := mul_le_mul_of_nonneg_right
        ((norm_le_pi_norm (x k) i).trans (hxv k)) (norm_nonneg _)
      _ = _ := mul_comm _ _
  have hBase : ‖B₀ k‖ / N k ≤ B₁ := (div_le_iff₀ hPos).2 hBnd
  have hGap' : ‖t k - u k‖ * B₁ < ε * ‖q‖ / 8 := by
    have hh : ‖t k - u k‖ * (8 * (B₁ + 1)) < ε * ‖q‖ :=
      (lt_div_iff₀ (by positivity)).1 hGap
    nlinarith [norm_nonneg (t k - u k)]
  have hR' : ‖R k‖ / N k < ε * ‖q‖ / 8 := by
    simpa only [k,Q,f,N,R,Function.comp_apply,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (hN _).le] using hRsmall
  have hUp : ‖L k (v k)‖ / N k < ε * ‖q‖ / 4 := by
    rw [hSec]
    have hh := div_le_div_of_nonneg_right (norm_add_le ((t k - u k) * B₀ k) (R k)) hPos.le
    rw [norm_mul,add_div,mul_div_assoc] at hh
    have hA := (mul_le_mul_of_nonneg_left hBase (norm_nonneg (t k - u k))).trans_lt hGap'
    exact hh.trans_lt (by linarith)
  have hBad' := div_le_div_of_nonneg_right (hBad k) hPos.le
  rw [mul_div_assoc] at hBad'
  have hlo := (mul_lt_mul_of_pos_left hLow hε).trans_le hBad'
  nlinarith [mul_pos hε hqpos]

#print axioms no_relativeNewton_bad_secant_sequence

end
end MumfordUpstream.CubicAmbientTopology
