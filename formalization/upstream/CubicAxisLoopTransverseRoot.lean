import MumfordUpstream.CubicWitnessAxisPeriod
import Mathlib.Analysis.Analytic.Polynomial

/-! Uniform transverse square root over a compact loop in the actual
axis double cover, for replacing an axis circle by that loop. -/

namespace MumfordUpstream.CubicFacetPoleResidues

open Complex Filter Metric Polynomial Set Topology
open scoped ContDiff

noncomputable section
set_option maxHeartbeats 2100000

/-- The square root of the transverse equation, normalized to the
value of the chosen loop on the central slice. -/
def axisTransverseRoot (z : ℝ → ℂ) (ψ : ℂ[X]) (t : ℝ) (p : ℂ × ℂ) : ℂ :=
  z t * Complex.exp ((1/2 : ℂ) * Complex.log (1 + (p.2 - ψ.eval p.1)/(z t)^2))

/-- A single transverse polydisc works all along a compact loop
that avoids the branch points, and the root agrees on its endpoint
identification. -/
private theorem exists_axisTransverseRoot_positive (z : ℝ → ℂ) (ψ : ℂ[X])
    (hψ : ψ.eval 0 = 0) (hz : ContinuousOn z (Icc 0 1))
    (hz₀ : ∀ t ∈ Icc (0 : ℝ) 1, z t ≠ 0) (hEnds : z 1 = z 0) :
    ∃ R : ℝ, 0 < R ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ ball 0 R ×ˢ ball 0 R,
        0 < (1 + (p.2 - ψ.eval p.1)/(z t)^2).re) ∧
      axisTransverseRoot z ψ 1 = axisTransverseRoot z ψ 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        axisTransverseRoot z ψ t (0,0) = z t ∧
        AnalyticOnNhd ℂ (axisTransverseRoot z ψ t) (ball 0 R ×ˢ ball 0 R) ∧
        ∀ p ∈ ball 0 R ×ˢ ball 0 R,
          (axisTransverseRoot z ψ t p)^2 = (z t)^2 + p.2 - ψ.eval p.1 ∧
            axisTransverseRoot z ψ t p ≠ 0 := by
  let S := Icc (0 : ℝ) 1
  let Z : S → ℂ := z ∘ Subtype.val
  have hZ : Continuous Z := continuousOn_iff_continuous_restrict.mp hz
  let B (p : S × (ℂ × ℂ)) : ℂ :=
    1 + (p.2.2 - ψ.eval p.2.1)/(Z p.1)^2
  have hB : Continuous B := continuous_const.add <|
    (continuous_snd.snd.sub (ψ.continuous.comp continuous_snd.fst)).div
      (((hZ.comp continuous_fst).pow 2)) (fun p => pow_ne_zero _ (hz₀ p.1 p.1.property))
  let U : Set (S × (ℂ × ℂ)) := {p | 0 < (B p).re}
  have hU : IsOpen U := isOpen_lt continuous_const (Complex.continuous_re.comp hB)
  have hZ0 (t : S) : (t,(0 : ℂ × ℂ)) ∈ U := by
    change 0 < (1 + ((0 : ℂ)-ψ.eval 0)/(Z t)^2).re
    simp [hψ]
  have hC : IsCompact (univ : Set S) := isCompact_univ_iff.mpr (isCompact_iff_compactSpace.mp isCompact_Icc)
  have hN : U ∈ (𝓝ˢ (univ : Set S)) ×ˢ 𝓝 (0 : ℂ × ℂ) :=
    hC.mem_nhdsSet_prod_of_forall (fun t _ => by rw [← nhds_prod_eq]; exact hU.mem_nhds (hZ0 t))
  obtain ⟨A,hA,V,hV,hProd⟩ := Filter.mem_prod_iff.mp hN
  obtain ⟨R,hR,hBall⟩ := Metric.mem_nhds_iff.mp hV
  have hPos (t : ℝ) (ht : t ∈ S) (p : ℂ × ℂ) (hp : p ∈ ball 0 R ×ˢ ball 0 R) :
      0 < (1 + (p.2 - ψ.eval p.1)/(z t)^2).re := by
    have hp' : p ∈ ball (0 : ℂ × ℂ) R := by
      rw [mem_ball, Prod.dist_eq]
      exact max_lt (mem_ball.mp hp.1) (mem_ball.mp hp.2)
    have hpV : p ∈ V := hBall hp'
    have hPair : (⟨t,ht⟩,p) ∈ A ×ˢ V :=
      ⟨subset_of_mem_nhdsSet hA (mem_univ (⟨t,ht⟩ : S)), hpV⟩
    have hm : ((⟨t, ht⟩ : S), p) ∈ U := hProd hPair
    change 0 < (1 + (p.2 - ψ.eval p.1)/(z t)^2).re at hm
    exact hm
  refine ⟨R,hR,hPos,?_,fun t ht => ?_⟩
  · funext p
    simp [axisTransverseRoot,hEnds]
  · have hzt := hz₀ t ht
    refine ⟨by simp [axisTransverseRoot,hψ],?_,?_⟩
    · intro p hp
      let b (p : ℂ × ℂ) := 1 + (p.2-ψ.eval p.1)/(z t)^2
      have hP : AnalyticAt ℂ (fun y : ℂ => ψ.eval y) p.1 :=
        (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) ψ) p.1 (mem_univ _)
      have hB' : AnalyticAt ℂ b p :=
        analyticAt_const.add ((analyticAt_snd.sub
          (AnalyticAt.comp (g := fun y => ψ.eval y) (f := Prod.fst) hP analyticAt_fst)).div
            analyticAt_const (pow_ne_zero _ hzt))
      have hL : AnalyticAt ℂ Complex.log (b p) :=
        analyticAt_clog (Complex.mem_slitPlane_iff.mpr (Or.inl (hPos t ht p hp)))
      have hE : AnalyticAt ℂ (fun p => Complex.exp ((1/2 : ℂ)*Complex.log (b p))) p :=
        analyticAt_cexp.comp (analyticAt_const.mul (hL.comp hB'))
      exact analyticAt_const.mul hE
    · intro p hp
      let b := 1 + (p.2-ψ.eval p.1)/(z t)^2
      have hb : b ≠ 0 := by
        intro h
        have hh := hPos t ht p hp
        change 0 < b.re at hh
        rw [h,Complex.zero_re] at hh
        exact lt_irrefl _ hh
      change (z t * Complex.exp ((1/2 : ℂ) * Complex.log b))^2 = _ ∧
        z t * Complex.exp ((1/2 : ℂ) * Complex.log b) ≠ 0
      refine ⟨?_,mul_ne_zero hzt (Complex.exp_ne_zero _)⟩
      rw [mul_pow, ← Complex.exp_nat_mul]
      change (z t)^2 * Complex.exp ((2 : ℂ)*(1/2 * Complex.log b)) = _
      rw [show (2 : ℂ)*(1/2 * Complex.log b) = Complex.log b by ring, Complex.exp_log hb]
      dsimp [b]
      field_simp [hzt]
      ring

/-- A transverse polydisc and its square root along a closed contour. -/
theorem exists_axisTransverseRoot (z : ℝ → ℂ) (ψ : ℂ[X])
    (hψ : ψ.eval 0 = 0) (hz : ContinuousOn z (Icc 0 1))
    (hz₀ : ∀ t ∈ Icc (0 : ℝ) 1, z t ≠ 0) (hEnds : z 1 = z 0) :
    ∃ R : ℝ, 0 < R ∧
      axisTransverseRoot z ψ 1 = axisTransverseRoot z ψ 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        axisTransverseRoot z ψ t (0,0) = z t ∧
        AnalyticOnNhd ℂ (axisTransverseRoot z ψ t) (ball 0 R ×ˢ ball 0 R) ∧
        ∀ p ∈ ball 0 R ×ˢ ball 0 R,
          (axisTransverseRoot z ψ t p)^2 = (z t)^2 + p.2 - ψ.eval p.1 ∧
            axisTransverseRoot z ψ t p ≠ 0 := by
  obtain ⟨R,hR,_,hEnds',hRoot⟩ := exists_axisTransverseRoot_positive z ψ hψ hz hz₀ hEnds
  exact ⟨R,hR,hEnds',hRoot⟩

/-- The root depends on the periodic loop only through its value. -/
theorem axisTransverseRoot_periodic (z : ℝ → ℂ) (ψ : ℂ[X])
    (hz : Function.Periodic z 1) : Function.Periodic (axisTransverseRoot z ψ) 1 := by
  intro t
  funext p
  simp only [axisTransverseRoot,hz t]

/-- Joint real smoothness and transverse complex analyticity on the same
polydisc, all along the smooth periodic contour. -/
theorem exists_axisTransverseRoot_smooth (z : ℝ → ℂ) (ψ : ℂ[X])
    (hψ : ψ.eval 0 = 0) (hZ : ContDiff ℝ ∞ z) (hz : Function.Periodic z 1)
    (hz₀ : ∀ t, z t ≠ 0) :
    ∃ R : ℝ, 0 < R ∧
      (∀ t p, p ∈ ball 0 R ×ˢ ball 0 R →
        ContDiffAt ℝ ∞ (fun x : ℝ × (ℂ × ℂ) => axisTransverseRoot z ψ x.1 x.2) (t,p)) ∧
      ∀ t : ℝ,
        axisTransverseRoot z ψ t (0,0) = z t ∧
        AnalyticOnNhd ℂ (axisTransverseRoot z ψ t) (ball 0 R ×ˢ ball 0 R) ∧
        ∀ p ∈ ball 0 R ×ˢ ball 0 R,
          (axisTransverseRoot z ψ t p)^2 = (z t)^2 + p.2 - ψ.eval p.1 ∧
            axisTransverseRoot z ψ t p ≠ 0 := by
  have hEnds : z 1 = z 0 := by simpa only [zero_add] using hz 0
  obtain ⟨R,hR,hPos,_,hRoot⟩ := exists_axisTransverseRoot_positive z ψ hψ
    hZ.continuous.continuousOn (fun t _ => hz₀ t) hEnds
  have reduce (t : ℝ) : ∃ s ∈ Icc (0 : ℝ) 1, z s = z t := by
    let s := t - ((⌊t⌋ : ℤ) : ℝ)
    refine ⟨s,⟨sub_nonneg.mpr (Int.floor_le t),?_⟩,?_⟩
    · apply sub_le_iff_le_add.mpr
      linarith [Int.lt_floor_add_one t]
    · simpa only [s,mul_one] using hz.sub_int_mul_eq (x := t) ⌊t⌋
  refine ⟨R,hR,?_,?_⟩
  · intro t p hp
    obtain ⟨s,hs,hsz⟩ := reduce t
    let B (x : ℝ × (ℂ × ℂ)) := 1 + (x.2.2 - ψ.eval x.2.1)/(z x.1)^2
    have hPos' : (B (t,p)) ∈ Complex.slitPlane := by
      apply Complex.mem_slitPlane_iff.mpr
      left
      change 0 < (1 + (p.2 - ψ.eval p.1)/(z t)^2).re
      rw [← hsz]
      exact hPos s hs p hp
    have h1 : ContDiffAt ℝ ∞ (fun x : ℝ × (ℂ × ℂ) => z x.1) (t,p) :=
      hZ.contDiffAt.comp (t,p) contDiff_fst.contDiffAt
    have hψ' : ContDiffAt ℝ ∞ (fun w : ℂ => ψ.eval w) p.1 :=
      ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) ψ) p.1 (mem_univ _)).contDiffAt.restrict_scalars ℝ
    have harg : ContDiff ℝ ∞ (fun x : ℝ × (ℂ × ℂ) => x.2.1) :=
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℂ))).contDiff
    have hP : ContDiffAt ℝ ∞ (fun x : ℝ × (ℂ × ℂ) => ψ.eval x.2.1) (t,p) :=
      ContDiffAt.comp (f := fun x : ℝ × (ℂ × ℂ) => x.2.1)
        (g := fun w : ℂ => ψ.eval w) (t,p) hψ' harg.contDiffAt
    have hV : ContDiff ℝ ∞ (fun x : ℝ × (ℂ × ℂ) => x.2.2) :=
      contDiff_snd.comp contDiff_snd
    have hB : ContDiffAt ℝ ∞ B (t,p) := by
      unfold B
      simp only [div_eq_mul_inv]
      exact contDiffAt_const.add ((hV.contDiffAt.sub hP).mul
        ((h1.pow 2).inv (pow_ne_zero _ (hz₀ t))))
    have hLog : ContDiffAt ℝ ∞ Complex.log (B (t,p)) :=
      (analyticAt_clog hPos').contDiffAt.restrict_scalars ℝ
    have hE : ContDiff ℝ ∞ Complex.exp := Complex.contDiff_exp
    have hArg : ContDiffAt ℝ ∞ (fun x => (1/2 : ℂ) * Complex.log (B x)) (t,p) :=
      contDiffAt_const.mul (hLog.comp (t,p) hB)
    exact h1.mul (hE.contDiffAt.comp (t,p) hArg)
  · intro t
    obtain ⟨s,hs,hsz⟩ := reduce t
    have hF : axisTransverseRoot z ψ t = axisTransverseRoot z ψ s := by
      funext p
      simp only [axisTransverseRoot,hsz]
    rw [hF,← hsz]
    exact hRoot s hs

#print axioms exists_axisTransverseRoot_smooth

/-- At either actual witness point, an axis with nonzero period admits
square-root lifts on a single transverse polydisc along the whole loop. -/
theorem witnessAxis_exists_transverse_loop (j : Fin 2) (a b : Mumford.Cubic.NewtonAxis) :
    let H := Mumford.Cubic.checkedFaceCoefficients ℂ
    let ψ := H.quartic j b
    ∃ (q z : ℝ → ℂ) (R : ℝ), 0 < R ∧ q 1 = q 0 ∧
      axisTransverseRoot z ψ 1 = axisTransverseRoot z ψ 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        q t ≠ 0 ∧ axisTransverseRoot z ψ t (0,0) = z t ∧
        AnalyticOnNhd ℂ (axisTransverseRoot z ψ t) (ball 0 R ×ˢ ball 0 R) ∧
        ∀ p ∈ ball 0 R ×ˢ ball 0 R,
          (axisTransverseRoot z ψ t p)^2 + (H.quartic j a).eval (q t) +
            ψ.eval p.1 + H.constant j = p.2 ∧ axisTransverseRoot z ψ t p ≠ 0) ∧
      (∫ t in (0 : ℝ)..1, deriv q t / z t) ≠ 0 := by
  let H := Mumford.Cubic.checkedFaceCoefficients ℂ
  let ψ := H.quartic j b
  obtain ⟨q,z,hq,zEnds,_,hz,hBranch,hPer⟩ := witnessAxis_exists_closed_period j a
  have hψ : ψ.eval 0 = 0 := (Polynomial.coeff_zero_eq_eval_zero _).symm.trans (H.constant_zero j b)
  obtain ⟨R,hR,hZ,hRoot⟩ := exists_axisTransverseRoot z ψ hψ hz
    (fun t ht => (hBranch t ht).2.2) zEnds
  refine ⟨q,z,R,hR,hq,hZ,fun t ht => ?_,hPer⟩
  obtain ⟨hAt,hAn,hEq⟩ := hRoot t ht
  refine ⟨(hBranch t ht).2.1,hAt,hAn,fun p hp => ⟨?_,(hEq p hp).2⟩⟩
  rw [(hEq p hp).1]
  linear_combination (hBranch t ht).1

#print axioms witnessAxis_exists_transverse_loop

end
end MumfordUpstream.CubicFacetPoleResidues
