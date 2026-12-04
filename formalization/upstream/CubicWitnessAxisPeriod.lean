import MumfordUpstream.CubicWitnessAxisFactors
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! A nonzero normalized period along an interval between adjacent
real branch points of one of the witness quartics. -/

namespace MumfordUpstream.CubicFacetPoleResidues

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff

noncomputable section
set_option maxHeartbeats 1800000

/-- The normalized holomorphic coordinate on the double traverse of
the interval between the first two branch points. -/
def axisIntervalCoordinate (a b : ℝ) (w : ℂ) : ℂ :=
  (a : ℂ) + ((b-a : ℝ) : ℂ) * (Complex.sin ((Real.pi : ℂ) * w))^2

private def realAxisIntervalCoordinate (a b t : ℝ) : ℝ :=
  a + (b-a) * (Real.sin (Real.pi*t))^2

private theorem realAxisIntervalCoordinate_mem {a b : ℝ} (hab : a < b) (t : ℝ) :
    realAxisIntervalCoordinate a b t ∈ Icc a b := by
  have hn : 0 ≤ (Real.sin (Real.pi*t))^2 := sq_nonneg _
  have hl : (Real.sin (Real.pi*t))^2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi*t), sq_nonneg (Real.cos (Real.pi*t))]
  refine ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab.le) hn), ?_⟩
  have h := mul_le_of_le_one_right (sub_nonneg.mpr hab.le) hl
  dsimp [realAxisIntervalCoordinate]
  linarith

private theorem axisIntervalCoordinate_ofReal (a b t : ℝ) :
    axisIntervalCoordinate a b (t : ℂ) = (realAxisIntervalCoordinate a b t : ℂ) := by
  simp [axisIntervalCoordinate, realAxisIntervalCoordinate]

/-- The remaining two factors, after using the first two factors to
parametrize the closed path. -/
def axisTailProduct (a b c d : ℝ) (w : ℂ) : ℂ :=
  ((c : ℂ) - axisIntervalCoordinate a b w) * ((d : ℂ) - axisIntervalCoordinate a b w)

/-- The chosen square root of the remaining factors. On the real
diameter it is positive. -/
def axisTailRoot (a b c d : ℝ) (w : ℂ) : ℂ :=
  Complex.exp ((1/2 : ℂ) * Complex.log (axisTailProduct a b c d w))

private def tailReal (a b c d t : ℝ) : ℝ :=
  (c - realAxisIntervalCoordinate a b t) * (d - realAxisIntervalCoordinate a b t)

private theorem tailReal_pos {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) (t : ℝ) :
    0 < tailReal a b c d t := by
  have h := (realAxisIntervalCoordinate_mem hab t).2
  exact mul_pos (sub_pos.mpr (h.trans_lt hbc)) (sub_pos.mpr (h.trans_lt (hbc.trans hcd)))

private theorem axisTailProduct_ofReal (a b c d t : ℝ) :
    axisTailProduct a b c d (t : ℂ) = (tailReal a b c d t : ℂ) := by
  simp [axisTailProduct, tailReal, axisIntervalCoordinate_ofReal]

private def realAxisIntegrand (a b c d t : ℝ) : ℝ :=
  Real.exp (-(1/2 : ℝ) * Real.log (tailReal a b c d t))

private theorem axisTailRoot_inverse_ofReal {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (t : ℝ) :
    (axisTailRoot a b c d (t : ℂ))⁻¹ = (realAxisIntegrand a b c d t : ℂ) := by
  rw [axisTailRoot, ← Complex.exp_neg, axisTailProduct_ofReal,
    ← Complex.ofReal_log (tailReal_pos hab hbc hcd t).le]
  simp [realAxisIntegrand]

/-- The normalized period is a strictly positive real integral, hence
nonzero, at the unshifted real path. -/
theorem axisInterval_normalizedPeriod_ne_zero {a b c d : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (∫ t in (0 : ℝ)..1, (axisTailRoot a b c d (t : ℂ))⁻¹) ≠ 0 := by
  have hQ : Continuous (realAxisIntervalCoordinate a b) :=
    continuous_const.add (continuous_const.mul
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2))
  have hTail : Continuous (tailReal a b c d) :=
    (continuous_const.sub hQ).mul (continuous_const.sub hQ)
  have hLog : Continuous (fun t => Real.log (tailReal a b c d t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (Real.continuousAt_log (ne_of_gt (tailReal_pos hab hbc hcd t))).comp hTail.continuousAt
  have hR : Continuous (realAxisIntegrand a b c d) := Real.continuous_exp.comp (continuous_const.mul hLog)
  have hPos : (0 : ℝ) < ∫ t in (0 : ℝ)..1, realAxisIntegrand a b c d t :=
    intervalIntegral.integral_pos zero_lt_one hR.continuousOn
      (fun t _ => (Real.exp_pos _).le) ⟨0, by norm_num, Real.exp_pos _⟩
  simp_rw [axisTailRoot_inverse_ofReal hab hbc hcd]
  rw [intervalIntegral.integral_ofReal]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt hPos)

#print axioms axisInterval_normalizedPeriod_ne_zero

/-- The complex root on the interval double traverse, with a chosen
square root of the leading coefficient. -/
def axisLoopRoot (a b c d : ℝ) (ℓ : ℂ) (w : ℂ) : ℂ :=
  ℓ * ((b-a : ℝ) : ℂ) * Complex.sin ((Real.pi : ℂ) * w) *
    Complex.cos ((Real.pi : ℂ) * w) * axisTailRoot a b c d w

theorem axisIntervalCoordinate_periodic (a b : ℝ) (w : ℂ) :
    axisIntervalCoordinate a b (w+1) = axisIntervalCoordinate a b w := by
  unfold axisIntervalCoordinate
  rw [mul_add,mul_one,Complex.sin_add_pi,neg_sq]

theorem axisLoopRoot_periodic (a b c d : ℝ) (ℓ w : ℂ) :
    axisLoopRoot a b c d ℓ (w+1) = axisLoopRoot a b c d ℓ w := by
  unfold axisLoopRoot axisTailRoot axisTailProduct
  rw [axisIntervalCoordinate_periodic, mul_add, mul_one, Complex.sin_add_pi, Complex.cos_add_pi]
  ring

theorem axisLoopRoot_square (a b c d : ℝ) (ℓ w : ℂ)
    (h : axisTailProduct a b c d w ≠ 0) :
    axisLoopRoot a b c d ℓ w ^ 2 =
      -ℓ^2 * (axisIntervalCoordinate a b w-a) * (axisIntervalCoordinate a b w-b) *
        (axisIntervalCoordinate a b w-c) * (axisIntervalCoordinate a b w-d) := by
  let t := axisTailRoot a b c d w
  have ht : t^2 = axisTailProduct a b c d w := by
    change Complex.exp ((1/2 : ℂ) * Complex.log (axisTailProduct a b c d w))^2 = _
    rw [← Complex.exp_nat_mul]
    change Complex.exp ((2 : ℂ) * (1 / 2 * Complex.log (axisTailProduct a b c d w))) = _
    rw [show (2 : ℂ) * (1 / 2 * Complex.log (axisTailProduct a b c d w)) =
      Complex.log (axisTailProduct a b c d w) by ring, Complex.exp_log h]
  let s := Complex.sin ((Real.pi : ℂ)*w)
  let z := Complex.cos ((Real.pi : ℂ)*w)
  let q := axisIntervalCoordinate a b w
  have hQ : q = (a : ℂ) + ((b-a:ℝ):ℂ)*s^2 := rfl
  have hs : z^2 = 1 - s^2 := by
    have hsc := Complex.sin_sq_add_cos_sq ((Real.pi : ℂ)*w)
    change s^2 + z^2 = 1 at hsc
    linear_combination hsc
  change (ℓ * ((b-a : ℝ) : ℂ) * s * z * t)^2 =
    -ℓ^2 * (q-a) * (q-b) * (q-c) * (q-d)
  rw [mul_pow,mul_pow,mul_pow,mul_pow,ht,hs]
  change _ = _
  have hTail : axisTailProduct a b c d w = ((c : ℂ)-q)*((d : ℂ)-q) := rfl
  rw [hTail,hQ]
  push_cast
  ring

private theorem axisLoopRoot_ne_zero {a b c d : ℝ} (hab : a < b) {ℓ w : ℂ}
    (hℓ : ℓ ≠ 0) (hw : w.im ≠ 0) : axisLoopRoot a b c d ℓ w ≠ 0 := by
  have him : (((Real.pi : ℂ)*w).im) ≠ 0 := by
    simpa [Complex.mul_im] using mul_ne_zero (ne_of_gt Real.pi_pos) hw
  have hs : Complex.sin ((Real.pi : ℂ)*w) ≠ 0 := by
    intro h
    obtain ⟨k,hk⟩ := Complex.sin_eq_zero_iff.mp h
    exact him (by simpa [Complex.mul_im] using congrArg Complex.im hk)
  have hc : Complex.cos ((Real.pi : ℂ)*w) ≠ 0 := by
    intro h
    obtain ⟨k,hk⟩ := Complex.cos_eq_zero_iff.mp h
    exact him (by simpa [div_eq_mul_inv, Complex.mul_im] using congrArg Complex.im hk)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero hℓ (Complex.ofReal_ne_zero.mpr (ne_of_gt (sub_pos.mpr hab)))) hs) hc)
    (Complex.exp_ne_zero _)

/-- At points with nonzero imaginary part, the branch coordinate
and its normalized differential have the explicit derivative ratio. -/
theorem axisInterval_deriv_div_root {a b c d : ℝ} (hab : a < b) {ℓ w : ℂ}
    (hℓ : ℓ ≠ 0) (hw : w.im ≠ 0) :
    deriv (axisIntervalCoordinate a b) w / axisLoopRoot a b c d ℓ w =
      ((2 * (Real.pi : ℂ)) / ℓ) * (axisTailRoot a b c d w)⁻¹ := by
  have hD : HasDerivAt (axisIntervalCoordinate a b)
      (((b-a : ℝ) : ℂ) * (2 * Complex.sin ((Real.pi : ℂ)*w) *
        (Complex.cos ((Real.pi : ℂ)*w) * (Real.pi : ℂ)))) w := by
    have hLine : HasDerivAt (fun x : ℂ => (Real.pi : ℂ)*x) (Real.pi : ℂ) w := by
      simpa using ((hasDerivAt_id w).const_mul (Real.pi : ℂ))
    have h : HasDerivAt (fun x : ℂ => Complex.sin ((Real.pi : ℂ)*x))
        (Complex.cos ((Real.pi : ℂ)*w) * (Real.pi : ℂ)) w :=
      (Complex.hasDerivAt_sin _).comp w hLine
    change HasDerivAt (fun x : ℂ => (a : ℂ) + ((b-a : ℝ):ℂ) *
      (Complex.sin ((Real.pi : ℂ)*x))^2) _ w
    convert ((h.pow 2).const_mul ((b-a : ℝ) : ℂ)).const_add (a : ℂ) using 1 <;> norm_num
  have hR := axisLoopRoot_ne_zero (c := c) (d := d) hab hℓ hw
  have ht : axisTailRoot a b c d w ≠ 0 := Complex.exp_ne_zero _
  rw [hD.deriv]
  apply (div_eq_iff hR).mpr
  unfold axisLoopRoot
  field_simp [hℓ, ht]

#print axioms axisLoopRoot_square
#print axioms axisInterval_deriv_div_root

private def shiftedAxisTime (t e : ℝ) : ℂ := (t : ℂ) + (e : ℂ) * Complex.I

private theorem axisIntervalCoordinate_continuous (a b : ℝ) :
    Continuous (axisIntervalCoordinate a b) :=
  continuous_const.add (continuous_const.mul
    ((Complex.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2))

private theorem axisTailProduct_continuous (a b c d : ℝ) :
    Continuous (axisTailProduct a b c d) :=
  (continuous_const.sub (axisIntervalCoordinate_continuous a b)).mul
    (continuous_const.sub (axisIntervalCoordinate_continuous a b))

/-- The real interval loop can be shifted to avoid the branch points
while retaining its nonzero normalized period. -/
theorem exists_axisLoop_period_ne_zero {a b c d : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hNotZero : ∀ x ∈ Icc a b, x ≠ 0) {ℓ : ℂ} (hℓ : ℓ ≠ 0) :
    ∃ e : ℝ, 0 < e ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        axisIntervalCoordinate a b (shiftedAxisTime t e) ≠ 0 ∧
        axisLoopRoot a b c d ℓ (shiftedAxisTime t e) ≠ 0 ∧
        0 < (axisTailProduct a b c d (shiftedAxisTime t e)).re) ∧
      (∫ t in (0 : ℝ)..1, deriv (axisIntervalCoordinate a b) (shiftedAxisTime t e) /
        axisLoopRoot a b c d ℓ (shiftedAxisTime t e)) ≠ 0 := by
  let Q := axisIntervalCoordinate a b
  let P := axisTailProduct a b c d
  have hW : Continuous (fun x : ℝ × ℝ => shiftedAxisTime x.1 x.2) :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  let U : Set (ℝ × ℝ) :=
    {p | Q (shiftedAxisTime p.1 p.2) ≠ 0 ∧ 0 < (P (shiftedAxisTime p.1 p.2)).re}
  have hU : IsOpen U :=
    ((isOpen_ne (x := (0 : ℂ))).preimage ((axisIntervalCoordinate_continuous a b).comp hW)).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp ((axisTailProduct_continuous a b c d).comp hW)))
  have hR (t : ℝ) : (t,(0 : ℝ)) ∈ U := by
    change Q (shiftedAxisTime t 0) ≠ 0 ∧ 0 < (P (shiftedAxisTime t 0)).re
    have he : shiftedAxisTime t 0 = (t : ℂ) := by simp [shiftedAxisTime]
    rw [he]
    refine ⟨?_,?_⟩
    · change axisIntervalCoordinate a b (t : ℂ) ≠ 0
      rw [axisIntervalCoordinate_ofReal]
      exact Complex.ofReal_ne_zero.mpr (hNotZero _ (realAxisIntervalCoordinate_mem hab t))
    · change 0 < (axisTailProduct a b c d (t : ℂ)).re
      rw [axisTailProduct_ofReal, Complex.ofReal_re]
      exact tailReal_pos hab hbc hcd t
  have hN : U ∈ (𝓝ˢ (Icc (0 : ℝ) 1)) ×ˢ 𝓝 (0 : ℝ) :=
    isCompact_Icc.mem_nhdsSet_prod_of_forall
      (fun t _ => by rw [← nhds_prod_eq]; exact hU.mem_nhds (hR t))
  obtain ⟨S,hS,V,hV,hProd⟩ := Filter.mem_prod_iff.mp hN
  obtain ⟨R,hR₀,hBall⟩ := Metric.mem_nhds_iff.mp hV
  have hStrip (t e : ℝ) (ht : t ∈ Icc 0 1) (he : |e| < R) :
      (t,e) ∈ U :=
    hProd ⟨subset_of_mem_nhdsSet hS ht, hBall (mem_ball_zero_iff.mpr (by
      simpa only [Real.norm_eq_abs] using he))⟩
  let τ (t : ℝ) := max 0 (min 1 t)
  let v (e : ℝ) := max (-(R/2)) (min (R/2) e)
  have hτ : Continuous τ := continuous_const.max (continuous_const.min continuous_id)
  have hv : Continuous v := continuous_const.max (continuous_const.min continuous_id)
  have hτ' (t : ℝ) : τ t ∈ Icc 0 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hv' (e : ℝ) : |v e| < R := by
    apply abs_lt.mpr
    have hl : -(R/2) ≤ v e := le_max_left _ _
    have hu : v e ≤ R/2 := max_le (by linarith) (min_le_left _ _)
    exact ⟨by linarith,by linarith⟩
  let p (x : ℝ × ℝ) := P (shiftedAxisTime (τ x.2) (v x.1))
  have hp : Continuous p := (axisTailProduct_continuous a b c d).comp
    (hW.comp ((hτ.comp continuous_snd).prodMk (hv.comp continuous_fst)))
  have hLog : Continuous (fun x => Complex.log (p x)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hx : p x ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr
      (Or.inl (hStrip (τ x.2) (v x.1) (hτ' _) (hv' _)).2)
    have hc : ContinuousAt Complex.log (p x) := continuousAt_clog hx
    exact hc.comp (hp.continuousAt (x := x))
  let f (e t : ℝ) := (axisTailRoot a b c d (shiftedAxisTime (τ t) (v e)))⁻¹
  have hf : Continuous (Function.uncurry f) := by
    have h : Continuous (fun x => Complex.exp ((1/2 : ℂ) * Complex.log (p x))) :=
      Complex.continuous_exp.comp (continuous_const.mul hLog)
    exact h.inv₀ (fun _ => Complex.exp_ne_zero _)
  let G (e : ℝ) := ∫ t in (0 : ℝ)..1, f e t
  have hEqG : G = fun e => ∫ t in Icc (0 : ℝ) 1, f e t := by
    funext e
    unfold G
    rw [intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hC : Continuous G := hEqG ▸
    continuous_parametric_integral_of_continuous (μ := volume) hf isCompact_Icc
  have hEval (e : ℝ) (he : |e| ≤ R/2) :
      G e = ∫ t in (0 : ℝ)..1, (axisTailRoot a b c d (shiftedAxisTime t e))⁻¹ := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
    have hτt : τ t = t := max_eq_right ht'.1 |> fun h =>
      by simpa [τ, min_eq_right ht'.2] using h
    have hvE : v e = e := by
      simp [v, min_eq_right (abs_le.mp he).2, max_eq_right (abs_le.mp he).1]
    simp [f,hτt,hvE]
  have h₀ : G 0 ≠ 0 := by
    rw [hEval _ (by simpa using (half_pos hR₀).le)]
    simp [shiftedAxisTime, axisInterval_normalizedPeriod_ne_zero hab hbc hcd]
  have hOpen : IsOpen {e | G e ≠ 0} := (isOpen_ne (x := (0 : ℂ))).preimage hC
  obtain ⟨S,hS,hNZ⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds h₀)
  let e := min S (R/2)/2
  have he : 0 < e := half_pos (lt_min hS (half_pos hR₀))
  have heS : e < S := (half_lt_self (lt_min hS (half_pos hR₀))).trans_le (min_le_left _ _)
  have heR : e ≤ R/2 := (half_lt_self (lt_min hS (half_pos hR₀))).le.trans (min_le_right _ _)
  have he' : |e| ≤ R/2 := by rwa [abs_of_pos he]
  have hNZ' : G e ≠ 0 := hNZ (mem_ball_zero_iff.mpr (by simpa [Real.norm_eq_abs, abs_of_pos he] using heS))
  have hIm (t : ℝ) : (shiftedAxisTime t e).im ≠ 0 := by
    simpa [shiftedAxisTime, Complex.mul_im] using ne_of_gt he
  refine ⟨e,he,fun t ht => ?_,?_⟩
  · have h := hStrip t e ht (he'.trans_lt (half_lt_self hR₀))
    exact ⟨h.1, axisLoopRoot_ne_zero hab hℓ (hIm t), h.2⟩
  · simp_rw [axisInterval_deriv_div_root hab hℓ (hIm _), intervalIntegral.integral_const_mul, ← hEval e he']
    exact mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr
      (ne_of_gt Real.pi_pos))) hℓ) hNZ'

#print axioms exists_axisLoop_period_ne_zero

private theorem axisIntervalCoordinate_shiftDeriv (a b t e : ℝ) :
    deriv (fun v : ℝ => axisIntervalCoordinate a b (shiftedAxisTime v e)) t =
      deriv (axisIntervalCoordinate a b) (shiftedAxisTime t e) := by
  let w := shiftedAxisTime t e
  have hT : HasDerivAt (fun v : ℝ => shiftedAxisTime v e) (1 : ℂ) t := by
    simpa [shiftedAxisTime] using
      (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((e : ℂ) * Complex.I)
  have hSin : Differentiable ℂ (fun v : ℂ => Complex.sin ((Real.pi : ℂ) * v)) :=
    Complex.differentiable_sin.comp ((differentiable_const (Real.pi : ℂ)).mul differentiable_id)
  have hQ : Differentiable ℂ (axisIntervalCoordinate a b) :=
    (differentiable_const (a : ℂ)).add ((differentiable_const ((b-a : ℝ) : ℂ)).mul (hSin.pow 2))
  have hD := (hQ w).hasDerivAt.hasFDerivAt
  have hS := (hD.restrictScalars ℝ).comp_hasDerivAt t hT
  simpa [Function.comp_def, w] using hS.deriv

/-- For each actual witness quartic the contour extends to a smooth
periodic parameter, still avoiding the deleted points. -/
theorem witnessAxis_exists_smooth_closed_period (j : Fin 2) (i : Mumford.Cubic.NewtonAxis) :
    ∃ q z : ℝ → ℂ, Function.Periodic q 1 ∧ Function.Periodic z 1 ∧
      ContDiff ℝ ∞ q ∧ ContDiff ℝ ∞ z ∧
      (∀ t : ℝ,
        (z t)^2 + ((Mumford.Cubic.checkedFaceCoefficients ℂ).quartic j i).eval (q t) +
          (Mumford.Cubic.checkedFaceCoefficients ℂ).constant j = 0 ∧ q t ≠ 0 ∧ z t ≠ 0) ∧
      (∫ t in (0 : ℝ)..1, deriv q t / z t) ≠ 0 := by
  let A := Mumford.Cubic.witnessAxisRoots j i
  let L := Mumford.Cubic.witnessAxisLeading j i
  let ℓ := Complex.exp ((1/2 : ℂ) * Complex.log (L : ℂ))
  have hℓ : ℓ ≠ 0 := Complex.exp_ne_zero _
  have hL : (L : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Mumford.Cubic.witnessAxisLeading_ne_zero j i)
  have hℓsq : ℓ^2 = (L : ℂ) := by
    unfold ℓ
    rw [← Complex.exp_nat_mul]
    change Complex.exp ((2 : ℂ) * (1/2 * Complex.log (L : ℂ))) = _
    rw [show (2 : ℂ) * (1/2 * Complex.log (L : ℂ)) = Complex.log (L : ℂ) by ring,
      Complex.exp_log hL]
  obtain ⟨hab,hbc,hcd⟩ := Mumford.Cubic.witnessAxisRoots_increasing j i
  obtain ⟨e,_,hTube,hPeriod⟩ := exists_axisLoop_period_ne_zero
    hab hbc hcd (Mumford.Cubic.witnessAxisRoots_firstInterval_ne_zero j i) hℓ
  let q (t : ℝ) := axisIntervalCoordinate (A 0) (A 1) (shiftedAxisTime t e)
  let z (t : ℝ) := axisLoopRoot (A 0) (A 1) (A 2) (A 3) ℓ (shiftedAxisTime t e)
  have hOne (t : ℝ) : shiftedAxisTime (t+1) e = shiftedAxisTime t e + 1 := by
    simp [shiftedAxisTime]
    ring
  have hqP : Function.Periodic q 1 := by
    intro t
    change axisIntervalCoordinate _ _ (shiftedAxisTime (t+1) e) = _
    rw [hOne,axisIntervalCoordinate_periodic]
  have hzP : Function.Periodic z 1 := by
    intro t
    change axisLoopRoot _ _ _ _ _ (shiftedAxisTime (t+1) e) = _
    rw [hOne,axisLoopRoot_periodic]
  let G (t : ℝ) := ((A 2 : ℂ) - q t) * ((A 3 : ℂ) - q t)
  have hGP : Function.Periodic G 1 := by
    intro t
    change ((A 2 : ℂ) - q (t+1)) * ((A 3 : ℂ) - q (t+1)) = _
    rw [hqP t]
  have hAll (t : ℝ) : q t ≠ 0 ∧ z t ≠ 0 ∧ 0 < (G t).re := by
    let s := t - ((⌊t⌋ : ℤ) : ℝ)
    have hs : s ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le t), sub_le_iff_le_add.mpr (by linarith [Int.lt_floor_add_one t])⟩
    have hq' : q s = q t := by simpa only [s,mul_one] using hqP.sub_int_mul_eq (x := t) ⌊t⌋
    have hz' : z s = z t := by simpa only [s,mul_one] using hzP.sub_int_mul_eq (x := t) ⌊t⌋
    have hG' : G s = G t := by simpa only [s,mul_one] using hGP.sub_int_mul_eq (x := t) ⌊t⌋
    have hS := hTube s hs
    change q s ≠ 0 ∧ z s ≠ 0 ∧ 0 < (G s).re at hS
    rwa [hq',hz',hG'] at hS
  have hShift : ContDiff ℝ ∞ (fun t : ℝ => shiftedAxisTime t e) :=
    Complex.ofRealCLM.contDiff.add contDiff_const
  have hW : ContDiff ℝ ∞ (fun t : ℝ => (Real.pi : ℂ)*shiftedAxisTime t e) :=
    contDiff_const.mul hShift
  have hSin := (Complex.contDiff_sin.restrict_scalars ℝ).comp hW
  have hCos := (Complex.contDiff_cos.restrict_scalars ℝ).comp hW
  have hQ : ContDiff ℝ ∞ q := contDiff_const.add (contDiff_const.mul (hSin.pow 2))
  have hG : ContDiff ℝ ∞ G := (contDiff_const.sub hQ).mul (contDiff_const.sub hQ)
  have hLog : ContDiff ℝ ∞ (fun t => Complex.log (G t)) := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    have hx : G t ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (hAll t).2.2)
    have hl : ContDiffAt ℝ ∞ Complex.log (G t) :=
      (analyticAt_clog hx).contDiffAt.restrict_scalars ℝ
    exact hl.comp t hG.contDiffAt
  have hRoot : ContDiff ℝ ∞ (fun t => Complex.exp ((1/2 : ℂ) * Complex.log (G t))) :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp (contDiff_const.mul hLog)
  have hZ : ContDiff ℝ ∞ z :=
    ((contDiff_const.mul hSin).mul hCos).mul hRoot
  refine ⟨q,z,hqP,hzP,hQ,hZ,fun t => ?_,?_⟩
  · obtain ⟨hq,hz,hP⟩ := hAll t
    refine ⟨?_,hq,hz⟩
    have hP' : axisTailProduct (A 0) (A 1) (A 2) (A 3) (shiftedAxisTime t e) ≠ 0 := by
      intro he
      change 0 < (axisTailProduct (A 0) (A 1) (A 2) (A 3) (shiftedAxisTime t e)).re at hP
      rw [he, Complex.zero_re] at hP
      exact lt_irrefl _ hP
    have hZ := axisLoopRoot_square (A 0) (A 1) (A 2) (A 3) ℓ (shiftedAxisTime t e) hP'
    change (z t)^2 = _ at hZ
    rw [hℓsq] at hZ
    have hQ := Mumford.Cubic.witnessAxisFactorization_complex j i (q t)
    change _ = (L : ℂ) * (q t - (A 0 : ℂ)) * (q t - (A 1 : ℂ)) *
      (q t - (A 2 : ℂ)) * (q t - (A 3 : ℂ)) at hQ
    rw [hZ]
    linear_combination hQ
  · dsimp [q,z]
    simp_rw [axisIntervalCoordinate_shiftDeriv]
    exact hPeriod

/-- The same smooth contour, restricted to its fundamental interval. -/
theorem witnessAxis_exists_closed_period (j : Fin 2) (i : Mumford.Cubic.NewtonAxis) :
    ∃ q z : ℝ → ℂ, q 1 = q 0 ∧ z 1 = z 0 ∧
      ContinuousOn q (Icc 0 1) ∧ ContinuousOn z (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        (z t)^2 + ((Mumford.Cubic.checkedFaceCoefficients ℂ).quartic j i).eval (q t) +
          (Mumford.Cubic.checkedFaceCoefficients ℂ).constant j = 0 ∧ q t ≠ 0 ∧ z t ≠ 0) ∧
      (∫ t in (0 : ℝ)..1, deriv q t / z t) ≠ 0 := by
  obtain ⟨q,z,hq,hz,hcq,hcz,hEquation,hPeriod⟩ := witnessAxis_exists_smooth_closed_period j i
  refine ⟨q,z,?_,?_,hcq.continuous.continuousOn,hcz.continuous.continuousOn,
    fun t _ => hEquation t,hPeriod⟩
  · simpa only [zero_add] using hq 0
  · simpa only [zero_add] using hz 0

#print axioms witnessAxis_exists_smooth_closed_period
#print axioms witnessAxis_exists_closed_period

end
end MumfordUpstream.CubicFacetPoleResidues
