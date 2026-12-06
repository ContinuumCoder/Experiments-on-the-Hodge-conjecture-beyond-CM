import MumfordUpstream.RelativeNewtonSecantEstimate

/-! Whitney (b) for the marked section of the relative Newton family. -/

namespace MumfordUpstream.CubicAmbientTopology

open MvPolynomial Mumford.Cubic Filter Set
open scoped Topology ContDiff

noncomputable section

set_option maxHeartbeats 3400000

variable {ι : Type*} [Fintype ι]

private abbrev pScale (P : MvPolynomial ι (Polynomial ℂ)) (x : ι → ℂ) :=
  monomialScale (parameterSupport P) x

private theorem pScale_continuous (P : MvPolynomial ι (Polynomial ℂ)) :
    Continuous (pScale P) :=
  continuous_finsetSum _ (fun a _ => (continuous_monomialValue a).norm)

private abbrev derivativeOnSecant (P : MvPolynomial ι (Polynomial ℂ)) (t u : ℂ) (x : ι → ℂ) :=
  fderiv ℂ (parameterPolynomialEquation P) (t,x) ((t,x) - (u,0))

private abbrev secantNormProduct (P : MvPolynomial ι (Polynomial ℂ)) (t u : ℂ) (x : ι → ℂ) :=
  ‖fderiv ℂ (parameterPolynomialEquation P) (t,x)‖ * ‖(t,x) - (u,0)‖

private theorem defect_continuous (P : MvPolynomial ι (Polynomial ℂ)) (t u : ℂ) (ε : ℝ) :
    Continuous (fun x : ι → ℂ => ‖derivativeOnSecant P t u x‖ - ε * secantNormProduct P t u x) := by
  have hd := (parameterPolynomialEquation_contDiff P).continuous_fderiv (by norm_num)
  have hj : Continuous (fun x : ι → ℂ => (t,x)) := continuous_const.prodMk continuous_id
  have hv := hj.sub (continuous_const (y := (u,(0 : ι → ℂ))))
  exact ((hd.comp hj).clm_apply hv).norm.sub (((hd.comp hj).norm.mul hv.norm).const_mul ε)

private theorem exists_torus_approximation_of_bad_secant
    (P : MvPolynomial ι (Polynomial ℂ)) {S : Set ℂ} (hN : ConvenientFixedNewtonFamily S P)
    (t u : ℂ) (ht : t ∈ S) {x : ι → ℂ} (hx : x ≠ 0)
    (hEq : parameterPolynomialEquation P (t,x) = 0)
    (ε : ℝ) (hBad : ε * secantNormProduct P t u x < ‖derivativeOnSecant P t u x‖)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ y : ι → ℂ, (∀ i, y i ≠ 0) ∧ dist y x < δ ∧
      ‖parameterPolynomialEquation P (t,y) / (pScale P y : ℂ)‖ < δ ∧
      ε * secantNormProduct P t u y ≤ ‖derivativeOnSecant P t u y‖ := by
  let T : Set (ι → ℂ) := {x | ∀ i, x i ≠ 0}
  have hT : Dense T := by
    change Dense {x : ι → ℂ | ∀ i, x i ≠ 0}
    rw [show {x : ι → ℂ | ∀ i, x i ≠ 0} = Set.pi univ (fun _ : ι => ({(0 : ℂ)} : Set ℂ)ᶜ) by
      ext y
      simp [Set.mem_pi]]
    exact dense_pi _ (fun _ _ => dense_compl_singleton 0)
  let : NeBot (𝓝[T] x) := (mem_closure_iff_nhdsWithin_neBot).mp (hT x)
  have hEq' : ContinuousAt (fun y : ι → ℂ =>
      parameterPolynomialEquation P (t,y) / (pScale P y : ℂ)) x := by
    have hp : ContinuousAt (fun y : ι → ℂ => parameterPolynomialEquation P (t,y)) x :=
      ((parameterPolynomialEquation_contDiff P).continuous.comp
        ((continuous_const (y := t)).prodMk continuous_id)).continuousAt
    have hScale := (Complex.continuous_ofReal.comp (pScale_continuous P)).continuousAt (x := x)
    exact hp.div hScale (Complex.ofReal_ne_zero.mpr (parameterSupport_scale_pos P ht hN hx).ne')
  have htEq := hEq'.tendsto.norm
  rw [hEq,zero_div,norm_zero] at htEq
  have hb : 0 < ‖derivativeOnSecant P t u x‖ - ε * secantNormProduct P t u x := sub_pos.mpr hBad
  have hD := (defect_continuous P t u ε).continuousAt (x := x)
  have near : ∀ᶠ y in 𝓝[T] x, dist y x < δ := nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ)
  have eq : ∀ᶠ y in 𝓝[T] x, ‖parameterPolynomialEquation P (t,y) / (pScale P y : ℂ)‖ < δ :=
    nhdsWithin_le_nhds (htEq.eventually (Iio_mem_nhds hδ))
  have hDef : ∀ᶠ y in 𝓝[T] x, 0 < ‖derivativeOnSecant P t u y‖ - ε * secantNormProduct P t u y :=
    nhdsWithin_le_nhds (hD.eventually (Ioi_mem_nhds hb))
  have hSelf : ∀ᶠ y in 𝓝[T] x, y ∈ T := self_mem_nhdsWithin
  obtain ⟨y,hy,hnear,heq,hdef⟩ := (hSelf.and (near.and (eq.and hDef))).exists
  exact ⟨y,hy,hnear,heq,(sub_pos.mp hdef).le⟩

/-- The constant convenient, nondegenerate Newton boundary implies
Whitney (b) for the marked section, in the norm formulation used for the
two cubic sections. -/
theorem eyralOkaIsolatedNewtonWhitneyB : EyralOkaIsolatedNewtonWhitneyB := by
  intro J _ S P hS hN c hc x u hx hu hEvent
  classical
  have hNonempty : Nonempty J := by
    obtain ⟨n,_,_,_,hne,_⟩ := hEvent.exists
    by_contra hz
    let : IsEmpty J := not_nonempty_iff.mp hz
    exact hne (Subsingleton.elim _ _)
  let r (n : ℕ) : ℝ := ‖derivativeOnSecant P (x n).1 (u n) (x n).2‖ /
    secantNormProduct P (x n).1 (u n) (x n).2
  change Tendsto r atTop (𝓝 0)
  have hr (n : ℕ) : 0 ≤ r n := by
    exact div_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [Metric.tendsto_nhds]
  by_contra hh
  push Not at hh
  obtain ⟨ε,hε,hBad⟩ := hh
  have hFreq : ∃ᶠ n in atTop, ε ≤ r n := by
    simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (hr _),not_le] using hBad
  have hPick : ∀ n : ℕ, ∃ m, n ≤ m ∧ ε ≤ r m ∧
      (x m).1 ∈ S ∧ u m ∈ S ∧ parameterPolynomialEquation P (x m) = 0 ∧
      (x m).2 ≠ 0 ∧ fderiv ℂ (parameterPolynomialEquation P) (x m) ≠ 0 :=
    frequently_atTop.mp (hFreq.and_eventually hEvent)
  choose φ hφ hBig hMem hU hEq hX hL using hPick
  have hφ' : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  let t (n : ℕ) := (x (φ n)).1
  let y (n : ℕ) := (x (φ n)).2
  let u' (n : ℕ) := u (φ n)
  have ht : Tendsto t atTop (𝓝 c) := (continuous_fst.tendsto (c,0)).comp (hx.comp hφ')
  have hy : Tendsto y atTop (𝓝 0) := (continuous_snd.tendsto (c,0)).comp (hx.comp hφ')
  have hu' : Tendsto u' atTop (𝓝 c) := hu.comp hφ'
  have hAngle (n : ℕ) : (ε / 2) * secantNormProduct P (t n) (u' n) (y n) <
      ‖derivativeOnSecant P (t n) (u' n) (y n)‖ := by
    have hsec : (t n,y n) - (u' n,0) ≠ 0 := by
      intro hz
      apply hX n
      simpa only [t,y,Prod.snd_sub,Prod.snd_zero,sub_zero] using congrArg Prod.snd hz
    have hPos : 0 < secantNormProduct P (t n) (u' n) (y n) :=
      mul_pos (norm_pos_iff.mpr (hL n)) (norm_pos_iff.mpr hsec)
    have hLe := (le_div_iff₀ hPos).1 (hBig n)
    exact (mul_lt_mul_of_pos_right (show ε / 2 < ε by linarith) hPos).trans_le hLe
  let δ (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ₀ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose y' hy'T hy'near hy'Eq hy'Angle using fun n =>
    exists_torus_approximation_of_bad_secant P hN (t n) (u' n) (hMem n) (hX n) (hEq n)
      (ε / 2) (hAngle n) (δ n) (hδ n)
  have hy' : Tendsto y' atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    have hs : Tendsto (fun n => ‖y n‖ + δ n) atTop (𝓝 0) := by simpa using hy.norm.add hδ₀
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hs
    calc
      ‖y' n‖ = ‖(y' n - y n) + y n‖ := by rw [sub_add_cancel]
      _ ≤ ‖y' n - y n‖ + ‖y n‖ := norm_add_le _ _
      _ ≤ ‖y n‖ + δ n := by
        have he : ‖y' n - y n‖ ≤ δ n := by simpa only [dist_eq_norm] using (hy'near n).le
        linarith
  have hZero : Tendsto (fun n => parameterPolynomialEquation P (t n,y' n) / (pScale P (y' n) : ℂ))
      atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hy'Eq n).le) hδ₀)
  exact no_relativeNewton_bad_secant_sequence P hS hN c hc t u' ht hu' y' hy' hy'T hZero
    (ε / 2) (by positivity) hy'Angle

#print axioms eyralOkaIsolatedNewtonWhitneyB

end
end MumfordUpstream.CubicAmbientTopology
