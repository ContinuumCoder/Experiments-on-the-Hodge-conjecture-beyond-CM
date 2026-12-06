import MumfordUpstream.CubicWitnessAxisGeneralCube

/-! A nonzero closed period of an arbitrary smooth quartic double
cover. The contour is based on a closest pair of its branch points. -/

namespace MumfordUpstream.CubicFacetPoleResidues

open Complex Filter MeasureTheory Metric Polynomial Set Topology
open MumfordUpstream.CubicAnalyticJets
open scoped ContDiff

noncomputable section

set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

private def coord (w : ℂ) : ℂ := Complex.sin ((Real.pi : ℂ) * w) ^ 2

private theorem coord_eq (w : ℂ) : coord w = axisIntervalCoordinate 0 1 w := by
  simp [coord,axisIntervalCoordinate]

private theorem coord_periodic (w : ℂ) : coord (w + 1) = coord w := by
  simp only [coord_eq,axisIntervalCoordinate_periodic]

private theorem coord_continuous : Continuous coord :=
  (Complex.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2

private theorem coord_real (t : ℝ) : coord (t : ℂ) = ((Real.sin (Real.pi*t))^2 : ℝ) := by
  simp [coord]

private theorem coord_real_mem (t : ℝ) : (Real.sin (Real.pi*t))^2 ∈ Icc (0 : ℝ) 1 := by
  refine ⟨sq_nonneg _,?_⟩
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi*t),sq_nonneg (Real.cos (Real.pi*t))]

private def normalizedTail (c w : ℂ) : ℂ := 1 - coord w / c

private theorem normalizedTail_continuous (c : ℂ) : Continuous (normalizedTail c) :=
  continuous_const.sub (coord_continuous.div_const c)

private theorem normalizedTail_re_pos (c : ℂ) (hc : 1 ≤ ‖c‖) (hc₁ : c ≠ 1) (t : ℝ) :
    0 < (normalizedTail c (t : ℂ)).re := by
  have hb := coord_real_mem t
  let u := (Real.sin (Real.pi*t))^2
  have hInv : (c⁻¹).re ≤ 1 := by
    calc
      (c⁻¹).re ≤ ‖c⁻¹‖ := Complex.re_le_norm _
      _ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hc
  have hStrict : (c⁻¹).re < 1 := by
    by_contra! h
    have hEq := le_antisymm hInv h
    have hb : ‖c⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hc
    have hNorm := Complex.sq_norm c⁻¹
    rw [Complex.normSq_apply,hEq] at hNorm
    have hSquare := pow_le_pow_left₀ (norm_nonneg c⁻¹) hb 2
    have hI : (c⁻¹).im = 0 := by
      nlinarith [norm_nonneg c⁻¹,sq_nonneg (c⁻¹).im]
    have hOne : c⁻¹ = 1 := Complex.ext hEq hI
    apply hc₁
    exact inv_injective (hOne.trans inv_one.symm)
  rw [normalizedTail,Complex.sub_re,Complex.one_re,coord_real,div_eq_mul_inv,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  by_cases hu : u = 0
  · change 0 < 1 - u * (c⁻¹).re
    simp [hu]
  · have hPos : 0 < u := lt_of_le_of_ne hb.1 (Ne.symm hu)
    have h := mul_lt_mul_of_pos_left hStrict hPos
    have ht := h.trans_le (show u * 1 ≤ 1 by rw [mul_one]; exact hb.2)
    exact sub_pos.mpr ht

private def tailRoot (c d w : ℂ) : ℂ :=
  Complex.exp ((Complex.log (normalizedTail c w) + Complex.log (normalizedTail d w))/2)

private theorem tailRoot_ne_zero (c d w : ℂ) : tailRoot c d w ≠ 0 := Complex.exp_ne_zero _

private theorem tailRoot_sq (c d w : ℂ) (hc : normalizedTail c w ≠ 0) (hd : normalizedTail d w ≠ 0) :
    tailRoot c d w ^ 2 = normalizedTail c w * normalizedTail d w := by
  rw [tailRoot,← Complex.exp_nat_mul]
  change Complex.exp ((2 : ℂ) * ((Complex.log (normalizedTail c w) + Complex.log (normalizedTail d w))/2)) = _
  rw [show (2 : ℂ) * ((Complex.log (normalizedTail c w) + Complex.log (normalizedTail d w))/2) =
    Complex.log (normalizedTail c w) + Complex.log (normalizedTail d w) by ring,Complex.exp_add,
    Complex.exp_log hc,Complex.exp_log hd]

private theorem tailRoot_inv_re_pos (c d w : ℂ) (hc : 0 < (normalizedTail c w).re)
    (hd : 0 < (normalizedTail d w).re) : 0 < (tailRoot c d w)⁻¹.re := by
  let a := normalizedTail c w
  let b := normalizedTail d w
  have ha : |a.arg| < Real.pi/2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hc)
  have hb : |b.arg| < Real.pi/2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hd)
  let v := -((Complex.log a + Complex.log b)/2)
  have hv : v.im = -(a.arg + b.arg)/2 := by
    simp [v,Complex.log_im]
    ring
  have hcos : 0 < Real.cos v.im := Real.cos_pos_of_mem_Ioo (by
    rw [hv]
    obtain ⟨ha₁,ha₂⟩ := abs_lt.mp ha
    obtain ⟨hb₁,hb₂⟩ := abs_lt.mp hb
    constructor <;> linarith)
  change 0 < (Complex.exp ((Complex.log a + Complex.log b)/2))⁻¹.re
  rw [← Complex.exp_neg,Complex.exp_re]
  exact mul_pos (Real.exp_pos _) hcos

private def shiftedTime (t e : ℝ) : ℂ := (t : ℂ) + (e : ℂ) * Complex.I

private theorem shiftedTime_im (t e : ℝ) : (shiftedTime t e).im = e := by
  simp [shiftedTime,Complex.mul_im]

private theorem coord_cos (w : ℂ) : Complex.cos (2 * (Real.pi : ℂ) * w) = 1 - 2 * coord w := by
  rw [mul_assoc,Complex.cos_two_mul]
  have h := Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * w)
  unfold coord
  linear_combination 2 * h

/-- Two distinct shifts into the upper half-plane trace disjoint
ellipses, so only one shift can hit a prescribed deleted point. -/
private theorem shiftedCoord_eq_implies {t s e f : ℝ} (he : 0 < e) (hf : 0 < f)
    (h : coord (shiftedTime t e) = coord (shiftedTime s f)) : e = f := by
  have hcos : Complex.cos (2 * (Real.pi : ℂ) * shiftedTime t e) =
      Complex.cos (2 * (Real.pi : ℂ) * shiftedTime s f) := by
    rw [coord_cos,coord_cos,h]
  have hπ : (2 * (Real.pi : ℂ)).re = 2 * Real.pi := by simp [Complex.mul_re]
  obtain ⟨k,hk | hk⟩ := Complex.cos_eq_cos_iff.mp hcos
  · have him := congrArg Complex.im hk
    simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.intCast_re,
      Complex.intCast_im,Complex.re_ofNat,Complex.im_ofNat,mul_zero,zero_mul,add_zero,
      shiftedTime_im,hπ] at him
    rw [zero_add] at him
    exact (mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_pos.ne') him).symm
  · have him := congrArg Complex.im hk
    simp only [Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.intCast_re,
      Complex.intCast_im,Complex.re_ofNat,Complex.im_ofNat,mul_zero,zero_mul,add_zero,
      shiftedTime_im] at him
    rw [hπ] at him
    linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) he,
      mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) hf]

private theorem exists_small_shift (c d : ℂ) (hc : 1 ≤ ‖c‖) (hd : 1 ≤ ‖d‖)
    (hc₁ : c ≠ 1) (hd₁ : d ≠ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ e : ℝ, |e| < B →
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < (normalizedTail c (shiftedTime t e)).re ∧
        0 < (normalizedTail d (shiftedTime t e)).re) ∧
      (∫ t in (0 : ℝ)..1, (tailRoot c d (shiftedTime t e))⁻¹) ≠ 0 := by
  have hW : Continuous (fun x : ℝ × ℝ => shiftedTime x.1 x.2) :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  let U : Set (ℝ × ℝ) := {p | 0 < (normalizedTail c (shiftedTime p.1 p.2)).re ∧
    0 < (normalizedTail d (shiftedTime p.1 p.2)).re}
  have hU : IsOpen U := by
    have hC (k : ℂ) : IsOpen {p : ℝ × ℝ | 0 < (normalizedTail k (shiftedTime p.1 p.2)).re} :=
      isOpen_lt continuous_const (Complex.continuous_re.comp ((normalizedTail_continuous k).comp hW))
    exact (hC c).inter (hC d)
  have hU₀ (t : ℝ) : (t,(0 : ℝ)) ∈ U := by
    change 0 < (normalizedTail c (shiftedTime t 0)).re ∧ 0 < (normalizedTail d (shiftedTime t 0)).re
    simpa only [shiftedTime,Complex.ofReal_zero,zero_mul,add_zero] using
      ⟨normalizedTail_re_pos c hc hc₁ t,normalizedTail_re_pos d hd hd₁ t⟩
  have hN : U ∈ (𝓝ˢ (Icc (0 : ℝ) 1)) ×ˢ 𝓝 (0 : ℝ) :=
    isCompact_Icc.mem_nhdsSet_prod_of_forall
      (fun t _ => by rw [← nhds_prod_eq]; exact hU.mem_nhds (hU₀ t))
  obtain ⟨S,hS,V,hV,hProd⟩ := Filter.mem_prod_iff.mp hN
  obtain ⟨R,hR,hBall⟩ := Metric.mem_nhds_iff.mp hV
  have hStrip (t e : ℝ) (ht : t ∈ Icc 0 1) (he : |e| < R) : (t,e) ∈ U :=
    hProd ⟨subset_of_mem_nhdsSet hS ht,hBall (mem_ball_zero_iff.mpr (by
      simpa only [Real.norm_eq_abs] using he))⟩
  let τ (t : ℝ) := max 0 (min 1 t)
  let v (e : ℝ) := max (-(R/2)) (min (R/2) e)
  have hτ : Continuous τ := continuous_const.max (continuous_const.min continuous_id)
  have hv : Continuous v := continuous_const.max (continuous_const.min continuous_id)
  have hτ' (t : ℝ) : τ t ∈ Icc 0 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have hv' (e : ℝ) : |v e| < R := by
    apply abs_lt.mpr
    have hl : -(R/2) ≤ v e := le_max_left _ _
    have hu : v e ≤ R/2 := max_le (by linarith) (min_le_left _ _)
    exact ⟨by linarith,by linarith⟩
  let w (x : ℝ × ℝ) := shiftedTime (τ x.2) (v x.1)
  have hw : Continuous w := hW.comp ((hτ.comp continuous_snd).prodMk (hv.comp continuous_fst))
  have hLog (k : ℂ) (hk : ∀ t e, (t,e) ∈ U → 0 < (normalizedTail k (shiftedTime t e)).re) :
      Continuous (fun x => Complex.log (normalizedTail k (w x))) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hx := hk (τ x.2) (v x.1) (hStrip _ _ (hτ' _) (hv' _))
    have hL : ContinuousAt Complex.log (normalizedTail k (w x)) :=
      continuousAt_clog (Complex.mem_slitPlane_iff.mpr (Or.inl hx))
    exact ContinuousAt.comp (f := normalizedTail k ∘ w) (x := x) hL
      ((normalizedTail_continuous k).comp hw).continuousAt
  let f (e t : ℝ) := (tailRoot c d (shiftedTime (τ t) (v e)))⁻¹
  have hf : Continuous (Function.uncurry f) := by
    have hRoot : Continuous (fun x => tailRoot c d (w x)) :=
      Complex.continuous_exp.comp
        (((hLog c (fun _ _ hx => hx.1)).add (hLog d (fun _ _ hx => hx.2))).div_const 2)
    exact hRoot.inv₀ (fun _ => tailRoot_ne_zero _ _ _)
  let G (e : ℝ) := ∫ t in (0 : ℝ)..1, f e t
  have hEqG : G = fun e => ∫ t in Icc (0 : ℝ) 1, f e t := by
    funext e
    unfold G
    rw [intervalIntegral.integral_of_le zero_le_one,Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hG : Continuous G := hEqG ▸
    continuous_parametric_integral_of_continuous (μ := volume) hf isCompact_Icc
  have hEval (e : ℝ) (he : |e| ≤ R/2) : G e = ∫ t in (0 : ℝ)..1, (tailRoot c d (shiftedTime t e))⁻¹ := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
    have hτt : τ t = t := by
      dsimp only [τ]
      rw [min_eq_right ht'.2,max_eq_right ht'.1]
    have hvE : v e = e := by
      simp [v,min_eq_right (abs_le.mp he).2,max_eq_right (abs_le.mp he).1]
    simp [f,hτt,hvE]
  have hZero : G 0 ≠ 0 := by
    have hc : Continuous (fun t : ℝ => ((0 : ℝ),t)) := continuous_const.prodMk continuous_id
    have hComp : Continuous (Function.uncurry f ∘ (fun t : ℝ => ((0 : ℝ),t))) := hf.comp hc
    have hf₀ : Continuous (f 0) := by
      change Continuous (Function.uncurry f ∘ (fun t : ℝ => ((0 : ℝ),t)))
      exact hComp
    have hp (t : ℝ) : 0 < (f 0 t).re := by
      have hV : v 0 = 0 := by
        dsimp only [v]
        rw [min_eq_right (half_pos hR).le,max_eq_right (neg_nonpos.mpr (half_pos hR).le)]
      change 0 < (tailRoot c d (shiftedTime (τ t) (v 0)))⁻¹.re
      rw [hV]
      have hU := hU₀ (τ t)
      exact tailRoot_inv_re_pos _ _ _ hU.1 hU.2
    have hInt : IntervalIntegrable (f 0) volume 0 1 := hf₀.intervalIntegrable 0 1
    have hPos : (0 : ℝ) < ∫ t in (0 : ℝ)..1, (f 0 t).re :=
      intervalIntegral.integral_pos zero_lt_one (Complex.continuous_re.comp hf₀).continuousOn
        (fun t _ => (hp t).le) ⟨0,by norm_num,hp 0⟩
    have he := Complex.reCLM.intervalIntegral_comp_comm hInt
    change (∫ t in (0 : ℝ)..1, (f 0 t).re) = (G 0).re at he
    rw [he] at hPos
    exact fun h => by rw [h,Complex.zero_re] at hPos; exact lt_irrefl _ hPos
  have hOpen : IsOpen {e | G e ≠ 0} := (isOpen_ne (x := (0 : ℂ))).preimage hG
  obtain ⟨S,hS,hNZ⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hZero)
  let B := min S (R/2)
  refine ⟨B,lt_min hS (half_pos hR),fun e he => ?_⟩
  have hB : |e| ≤ R/2 := he.le.trans (min_le_right _ _)
  refine ⟨fun t ht => hStrip _ _ ht (hB.trans_lt (half_lt_self hR)),?_⟩
  rw [← hEval e hB]
  exact hNZ (mem_ball_zero_iff.mpr (by simpa only [Real.norm_eq_abs] using he.trans_le (min_le_left _ _)))

private theorem exists_shift_avoiding (v : ℂ) {B : ℝ} (hB : 0 < B) :
    ∃ e : ℝ, 0 < e ∧ e < B ∧ ∀ t : ℝ, coord (shiftedTime t e) ≠ v := by
  let e := B/2
  let e' := B/3
  have he : 0 < e := by dsimp [e]; positivity
  have he' : 0 < e' := by dsimp [e']; positivity
  by_cases h : ∃ t : ℝ, coord (shiftedTime t e) = v
  · obtain ⟨t,ht⟩ := h
    refine ⟨e',he',by dsimp [e']; linarith,fun s hs => ?_⟩
    have hEq := shiftedCoord_eq_implies he he' (ht.trans hs.symm)
    dsimp [e,e'] at hEq
    linarith
  · exact ⟨e,he,by dsimp [e]; linarith,fun t ht => h ⟨t,ht⟩⟩

private def loopRoot (ℓ c d w : ℂ) : ℂ :=
  ℓ * Complex.sin ((Real.pi : ℂ)*w) * Complex.cos ((Real.pi : ℂ)*w) * tailRoot c d w

private theorem loopRoot_periodic (ℓ c d w : ℂ) : loopRoot ℓ c d (w+1) = loopRoot ℓ c d w := by
  unfold loopRoot tailRoot normalizedTail
  rw [coord_periodic,mul_add,mul_one,Complex.sin_add_pi,Complex.cos_add_pi]
  ring

private theorem loopRoot_sq (ℓ c d w : ℂ)
    (hc : normalizedTail c w ≠ 0) (hd : normalizedTail d w ≠ 0) :
    loopRoot ℓ c d w ^ 2 = -ℓ^2 * coord w * (coord w - 1) * normalizedTail c w * normalizedTail d w := by
  have hC : Complex.cos ((Real.pi : ℂ)*w)^2 = 1 - coord w := by
    unfold coord
    linear_combination Complex.sin_sq_add_cos_sq ((Real.pi : ℂ)*w)
  rw [loopRoot,mul_pow,mul_pow,mul_pow,tailRoot_sq c d w hc hd,hC]
  change ℓ^2 * coord w * (1 - coord w) * (normalizedTail c w * normalizedTail d w) = _
  ring

private theorem loopRoot_ne_zero (ℓ c d w : ℂ) (hℓ : ℓ ≠ 0) (hw : w.im ≠ 0) :
    loopRoot ℓ c d w ≠ 0 := by
  have him : (((Real.pi : ℂ)*w).im) ≠ 0 := by
    simpa [Complex.mul_im] using mul_ne_zero (ne_of_gt Real.pi_pos) hw
  have hs : Complex.sin ((Real.pi : ℂ)*w) ≠ 0 := by
    intro h
    obtain ⟨k,hk⟩ := Complex.sin_eq_zero_iff.mp h
    exact him (by simpa [Complex.mul_im] using congrArg Complex.im hk)
  have hc : Complex.cos ((Real.pi : ℂ)*w) ≠ 0 := by
    intro h
    obtain ⟨k,hk⟩ := Complex.cos_eq_zero_iff.mp h
    exact him (by simpa [div_eq_mul_inv,Complex.mul_im] using congrArg Complex.im hk)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hℓ hs) hc) (tailRoot_ne_zero _ _ _)

private theorem coord_hasDerivAt (w : ℂ) :
    HasDerivAt coord (2 * Complex.sin ((Real.pi : ℂ)*w) * (Complex.cos ((Real.pi : ℂ)*w) * (Real.pi : ℂ))) w := by
  have hW : HasDerivAt (fun z : ℂ => (Real.pi : ℂ)*z) (Real.pi : ℂ) w := by
    simpa using (hasDerivAt_id w).const_mul (Real.pi : ℂ)
  have h : HasDerivAt (fun z : ℂ => Complex.sin ((Real.pi : ℂ)*z))
      (Complex.cos ((Real.pi : ℂ)*w) * (Real.pi : ℂ)) w :=
    (Complex.hasDerivAt_sin ((Real.pi : ℂ)*w)).comp w hW
  change HasDerivAt ((fun z : ℂ => Complex.sin ((Real.pi : ℂ)*z)) ^ 2) _ w
  simpa using h.pow 2

private theorem coord_shift_deriv (t e : ℝ) :
    deriv (fun s : ℝ => coord (shiftedTime s e)) t = deriv coord (shiftedTime t e) := by
  have hT : HasDerivAt (fun s : ℝ => shiftedTime s e) (1 : ℂ) t := by
    simpa [shiftedTime] using
      (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((e : ℂ) * Complex.I)
  have hD := (coord_hasDerivAt (shiftedTime t e)).hasFDerivAt.restrictScalars ℝ
  rw [(coord_hasDerivAt (shiftedTime t e)).deriv]
  simpa [Function.comp_def] using (hD.comp_hasDerivAt t hT).deriv

private theorem coord_deriv_div_loopRoot (ℓ c d w : ℂ) (hℓ : ℓ ≠ 0) (hw : w.im ≠ 0) :
    deriv coord w / loopRoot ℓ c d w = ((2 * (Real.pi : ℂ))/ℓ) * (tailRoot c d w)⁻¹ := by
  rw [(coord_hasDerivAt w).deriv]
  apply (div_eq_iff (loopRoot_ne_zero ℓ c d w hℓ hw)).mpr
  unfold loopRoot
  field_simp [hℓ,tailRoot_ne_zero]

/-- A smooth closed contour with nonzero period for the normalized
quartic, avoiding an arbitrary additional coordinate. -/
theorem normalizedQuartic_exists_period (c d v ℓ : ℂ)
    (hc : 1 ≤ ‖c‖) (hd : 1 ≤ ‖d‖) (hc₁ : c ≠ 1) (hd₁ : d ≠ 1) (hℓ : ℓ ≠ 0) :
    ∃ q z : ℝ → ℂ, Function.Periodic q 1 ∧ Function.Periodic z 1 ∧
      ContDiff ℝ ∞ q ∧ ContDiff ℝ ∞ z ∧
      (∀ t : ℝ, (z t)^2 = -ℓ^2 * q t * (q t - 1) * (1 - q t / c) * (1 - q t / d) ∧ q t ≠ v ∧ z t ≠ 0) ∧
      (∫ t in (0 : ℝ)..1, deriv q t / z t) ≠ 0 := by
  obtain ⟨B,hB,hShift⟩ := exists_small_shift c d hc hd hc₁ hd₁
  obtain ⟨e,he,heB,havoid⟩ := exists_shift_avoiding v hB
  obtain ⟨hTube,hPeriod⟩ := hShift e (by simpa only [abs_of_pos he] using heB)
  let q (t : ℝ) := coord (shiftedTime t e)
  let z (t : ℝ) := loopRoot ℓ c d (shiftedTime t e)
  have hOne (t : ℝ) : shiftedTime (t+1) e = shiftedTime t e + 1 := by simp [shiftedTime]; ring
  have hqp : Function.Periodic q 1 := fun t =>
    (congrArg coord (hOne t)).trans (coord_periodic _)
  have hzp : Function.Periodic z 1 := fun t =>
    (congrArg (loopRoot ℓ c d) (hOne t)).trans (loopRoot_periodic _ _ _ _)
  have hAll (t : ℝ) : 0 < (normalizedTail c (shiftedTime t e)).re ∧
      0 < (normalizedTail d (shiftedTime t e)).re := by
    let s := t - ((⌊t⌋ : ℤ) : ℝ)
    have hs : s ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le t),sub_le_iff_le_add.mpr (by linarith [Int.lt_floor_add_one t])⟩
    have hq' : q s = q t := by simpa only [s,mul_one] using hqp.sub_int_mul_eq (x := t) ⌊t⌋
    have hS := hTube s hs
    change 0 < (1 - q s / c).re ∧ 0 < (1 - q s / d).re at hS
    change 0 < (1 - q t / c).re ∧ 0 < (1 - q t / d).re
    rwa [hq'] at hS
  have hShiftDiff : ContDiff ℝ ∞ (fun t : ℝ => shiftedTime t e) :=
    Complex.ofRealCLM.contDiff.add contDiff_const
  have hR : ContDiff ℝ ∞ (fun t : ℝ => (Real.pi : ℂ)*shiftedTime t e) := contDiff_const.mul hShiftDiff
  have hSin := (Complex.contDiff_sin.restrict_scalars ℝ).comp hR
  have hCos := (Complex.contDiff_cos.restrict_scalars ℝ).comp hR
  have hq : ContDiff ℝ ∞ q := hSin.pow 2
  have hLog (k : ℂ) (hk : ∀ t, 0 < (normalizedTail k (shiftedTime t e)).re) :
      ContDiff ℝ ∞ (fun t => Complex.log (normalizedTail k (shiftedTime t e))) := by
    apply contDiff_iff_contDiffAt.mpr
    intro t
    have hl : ContDiffAt ℝ ∞ Complex.log (normalizedTail k (shiftedTime t e)) :=
      (analyticAt_clog (Complex.mem_slitPlane_iff.mpr (Or.inl (hk t)))).contDiffAt.restrict_scalars ℝ
    have hU : ContDiff ℝ ∞ (fun t => normalizedTail k (shiftedTime t e)) :=
      contDiff_const.sub (hq.div_const k)
    exact hl.comp t hU.contDiffAt
  have hTail : ContDiff ℝ ∞ (fun t => tailRoot c d (shiftedTime t e)) :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp
      (((hLog c (fun t => (hAll t).1)).add (hLog d (fun t => (hAll t).2))).div_const 2)
  have hz : ContDiff ℝ ∞ z := ((contDiff_const.mul hSin).mul hCos).mul hTail
  have hIm (t : ℝ) : (shiftedTime t e).im ≠ 0 := (shiftedTime_im t e).trans_ne he.ne'
  refine ⟨q,z,hqp,hzp,hq,hz,fun t => ?_,?_⟩
  · have h (k : ℂ) (hk : 0 < (normalizedTail k (shiftedTime t e)).re) :
        normalizedTail k (shiftedTime t e) ≠ 0 := fun hn => by
      rw [hn,Complex.zero_re] at hk
      exact lt_irrefl _ hk
    exact ⟨loopRoot_sq _ _ _ _ (h c (hAll t).1) (h d (hAll t).2),havoid t,
      loopRoot_ne_zero _ _ _ _ hℓ (hIm t)⟩
  · have hEq (t : ℝ) : deriv q t / z t = ((2 * (Real.pi : ℂ))/ℓ) * (tailRoot c d (shiftedTime t e))⁻¹ := by
      dsimp only [q,z]
      rw [coord_shift_deriv,coord_deriv_div_loopRoot ℓ c d _ hℓ (hIm t)]
    simp_rw [hEq,intervalIntegral.integral_const_mul]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) hℓ) hPeriod

#print axioms normalizedTail_re_pos
#print axioms tailRoot_inv_re_pos
#print axioms shiftedCoord_eq_implies
#print axioms exists_small_shift
#print axioms normalizedQuartic_exists_period

end
end MumfordUpstream.CubicFacetPoleResidues
