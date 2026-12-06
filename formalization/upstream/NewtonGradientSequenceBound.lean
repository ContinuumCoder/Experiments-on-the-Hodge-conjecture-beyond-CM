import MumfordUpstream.NewtonNonzeroGradientLimit

/-! The normalized logarithmic gradient bound remains valid when
some fibre coordinates vanish. -/

namespace Mumford.Cubic

open Filter Set MvPolynomial
open scoped Topology

noncomputable section
set_option maxHeartbeats 2200000

variable {ι : Type*} [Fintype ι]

abbrev normalizedLogPartial (S f : MvPolynomial ι ℂ) (x : ι → ℂ) (i : ι) : ℂ :=
  x i * eval x (pderiv i f) / (monomialScale S x : ℂ)

theorem monomialScale_continuous (S : MvPolynomial ι ℂ) : Continuous (monomialScale S) :=
  continuous_finsetSum _ (fun a _ => (continuous_monomialValue a).norm)

theorem normalizedLogPartial_continuousAt (S f : MvPolynomial ι ℂ) (hf : f.support ⊆ S.support)
    {x : ι → ℂ} (hs : 0 < monomialScale S x) (i : ι) :
    ContinuousAt (fun y => normalizedLogPartial S f y i) x := by
  simp only [normalizedLogPartial,logPartial_sum_monomialValue S f hf]
  exact (continuous_finsetSum _ (fun a _ =>
    continuous_const.mul (continuous_monomialValue a))).continuousAt.div
    (Complex.continuous_ofReal.comp (monomialScale_continuous S)).continuousAt
    (Complex.ofReal_ne_zero.mpr hs.ne')

private theorem exists_approximateLogPartialsOnTorus (S f : MvPolynomial ι ℂ) (hf : f.support ⊆ S.support)
    (x : ι → ℂ) (hs : 0 < monomialScale S x) (δ : ℝ) (hδ : 0 < δ) :
    ∃ y : ι → ℂ, (∀ i, y i ≠ 0) ∧ dist y x < δ ∧
      ∀ i, dist (normalizedLogPartial S f y i) (normalizedLogPartial S f x i) < δ := by
  let T : Set (ι → ℂ) := {x | ∀ i, x i ≠ 0}
  have hT : Dense T := by
    change Dense {x : ι → ℂ | ∀ i, x i ≠ 0}
    rw [show {x : ι → ℂ | ∀ i, x i ≠ 0} = Set.pi univ (fun _ : ι => ({(0 : ℂ)} : Set ℂ)ᶜ) by
      ext y
      simp [Set.mem_pi]]
    exact dense_pi _ (fun _ _ => dense_compl_singleton 0)
  let : NeBot (𝓝[T] x) := (mem_closure_iff_nhdsWithin_neBot).mp (hT x)
  have hSelf : ∀ᶠ y in 𝓝[T] x, y ∈ T := self_mem_nhdsWithin
  have hNear : ∀ᶠ y in 𝓝[T] x, dist y x < δ := nhdsWithin_le_nhds (Metric.ball_mem_nhds x hδ)
  have hGrad (i : ι) : ∀ᶠ y in 𝓝[T] x,
      dist (normalizedLogPartial S f y i) (normalizedLogPartial S f x i) < δ :=
    nhdsWithin_le_nhds
      ((normalizedLogPartial_continuousAt S f hf hs i).tendsto.eventually (Metric.ball_mem_nhds _ hδ))
  exact (hSelf.and (hNear.and (eventually_all.mpr hGrad))).exists

private theorem tendsto_zero_of_close_seq {E : Type*} [SeminormedAddCommGroup E] {x y : ℕ → E}
    (hx : Tendsto x atTop (𝓝 0)) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hNear : ∀ n, dist (y n) (x n) < δ n) : Tendsto y atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun n => δ n + ‖x n‖) atTop (𝓝 0) := by simpa using hδ.add hx.norm
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  calc
    ‖y n‖ = ‖(y n - x n) + x n‖ := by rw [sub_add_cancel]
    _ ≤ ‖y n - x n‖ + ‖x n‖ := norm_add_le _ _
    _ ≤ δ n + ‖x n‖ := add_le_add ((dist_eq_norm (y n) (x n)) ▸ (hNear n).le) le_rfl

/-- For a Newton nondegenerate limiting equation, logarithmic partials
cannot all tend to zero after normalization by the monomial scale. -/
theorem no_vanishing_normalizedLogPartials
    (S f₀ : MvPolynomial ι ℂ) (hSub : f₀.support ⊆ S.support)
    (hMin : ∀ (w : ι → ℝ), (∀ i, 0 < w i) → ∃ a ∈ f₀.support,
      ∀ b ∈ S.support, Finsupp.weight w a ≤ Finsupp.weight w b)
    (hND : ∀ (w : ι → ℝ), (∀ i, 0 < w i) → ∀ a ∈ f₀.support,
      (∀ b ∈ f₀.support, Finsupp.weight w a ≤ Finsupp.weight w b) →
      ∀ y : ι → ℂ, (∀ i, y i ≠ 0) →
        ∃ i, eval y (pderiv i (weightedHomogeneousComponent w (Finsupp.weight w a) f₀)) ≠ 0)
    (f : ℕ → MvPolynomial ι ℂ) (hSupp : ∀ n, (f n).support ⊆ S.support)
    (hCoeff : ∀ a, Tendsto (fun n => (f n).coeff a) atTop (𝓝 (f₀.coeff a)))
    (x : ℕ → ι → ℂ) (hx : Tendsto x atTop (𝓝 0))
    (hS : ∀ y : ι → ℂ, y ≠ 0 → 0 < monomialScale S y)
    (hx₀ : ∀ n, x n ≠ 0)
    (hGrad : ∀ i, Tendsto (fun n => normalizedLogPartial S (f n) (x n) i) atTop (𝓝 0)) : False := by
  classical
  let δ (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ₀ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose y hyT hyNear hyGrad using fun n =>
    exists_approximateLogPartialsOnTorus S (f n) (hSupp n) (x n) (hS _ (hx₀ n)) (δ n) (hδ n)
  have hy : Tendsto y atTop (𝓝 0) := tendsto_zero_of_close_seq hx hδ₀ hyNear
  obtain ⟨i₀,hi₀⟩ : ∃ i, x 0 i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx₀ 0 (funext h)
  have hyS (n : ℕ) : 0 < monomialScale S (y n) := hS _ (fun h => hyT n i₀ (congrFun h i₀))
  obtain ⟨φ,i,q,hφ,hq,hLim⟩ :=
    exists_nonzero_normalizedLogPartial_limit S f₀ hSub hMin hND f hSupp hCoeff y hy hyT hyS
  have hGrad' := tendsto_zero_of_close_seq (hGrad i) hδ₀ (fun n => hyGrad n i)
  exact hq (tendsto_nhds_unique hLim (hGrad'.comp hφ.tendsto_atTop))

#print axioms no_vanishing_normalizedLogPartials

end
end Mumford.Cubic
