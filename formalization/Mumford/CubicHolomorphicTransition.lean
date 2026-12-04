import Mumford.CubicPoleTransition
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Holomorphic coefficient gluing for the double-pole chart transition -/

namespace Mumford.Cubic

open Filter Metric Polynomial
open scoped Topology

private theorem entire_eq_constant_of_reciprocal {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : ContinuousAt g 0) (h : ∀ z : ℂ, z ≠ 0 → g z = f z⁻¹) :
    ∀ z, f z = g 0 := by
  have hinv : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have heq : (fun z : ℂ => g z⁻¹) =ᶠ[cocompact ℂ] f := by
    have hz : ({0}ᶜ : Set ℂ) ∈ cocompact ℂ := isCompact_singleton.compl_mem_cocompact
    filter_upwards [hz] with z hz
    have hz' : z ≠ 0 := by simpa using hz
    simpa using h z⁻¹ (inv_ne_zero hz')
  have ht : Tendsto f (cocompact ℂ) (𝓝 (g 0)) := (hg.tendsto.comp hinv).congr' heq
  exact fun z => hf.apply_eq_of_tendsto_cocompact z ht

/-- Two entire coefficients with the reciprocal transition for `O(d)`
are polynomial on each affine chart, with degree at most `d`. -/
theorem entire_section_of_reciprocal_transition (d : ℕ) {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ z : ℂ, z ≠ 0 → g z = z ^ d * f z⁻¹) :
    ∃ p : ℂ[X], p.natDegree ≤ d ∧ p.coeff d = g 0 ∧ ∀ z, p.eval z = f z := by
  induction d generalizing f g with
  | zero =>
      have h₀ : ∀ z : ℂ, z ≠ 0 → g z = f z⁻¹ := by simpa using h
      exact ⟨C (g 0), by simp, by simp, fun z => by
        rw [eval_C, entire_eq_constant_of_reciprocal hf (hg.continuous.continuousAt) h₀ z]⟩
  | succ d IH =>
      let f₀ (z : ℂ) := f z - g 0 * z ^ (d + 1)
      let g₀ := dslope g 0
      have hf₀ : Differentiable ℂ f₀ := by
        unfold f₀
        fun_prop
      have hg₀ : Differentiable ℂ g₀ := by
        exact differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
          hg.differentiableOn)
      have h₀ (z : ℂ) (hz : z ≠ 0) : g₀ z = z ^ d * f₀ z⁻¹ := by
        dsimp [g₀, f₀]
        rw [dslope_of_ne _ hz, slope_def_module, sub_zero, smul_eq_mul, h z hz, inv_pow, pow_succ]
        have hzpow : z ^ d ≠ 0 := pow_ne_zero _ hz
        field_simp
      obtain ⟨p, hp, _, hp₀⟩ := IH hf₀ hg₀ h₀
      refine ⟨p + monomial (d + 1) (g 0), ?_, ?_, fun z => ?_⟩
      · apply natDegree_le_iff_coeff_eq_zero.mpr
        intro n hn
        rw [coeff_add, (natDegree_le_iff_coeff_eq_zero.mp hp) n (by omega), coeff_monomial]
        simp [show d + 1 ≠ n by omega]
      · rw [coeff_add, (natDegree_le_iff_coeff_eq_zero.mp hp) (d + 1) (by omega), coeff_monomial]
        simp
      · rw [eval_add, eval_monomial, hp₀]
        dsimp [f₀]
        ring

section Homogeneity

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private theorem affine_line_nonzero {v w : V} (hv : v ≠ 0)
    (h : ¬∃ c : ℂ, w = c • v) (t : ℂ) : v + t • w ≠ 0 := by
  intro he
  have ht : t ≠ 0 := by
    intro hz
    apply hv
    simpa [hz] using he
  have htw : t • w = -v := eq_neg_of_add_eq_zero_right he
  apply h
  exact ⟨-(t⁻¹), calc
    w = t⁻¹ • (t • w) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
    _ = -(t⁻¹) • v := by rw [htw, smul_neg, neg_smul]⟩

private theorem homogeneousHolomorphic_add (F : V → ℂ) (hF : DifferentiableOn ℂ F ({0}ᶜ : Set V))
    (homogeneous : ∀ (c : ℂ) (v : V), F (c • v) = c * F v) (v w : V) : F (v + w) = F v + F w := by
  have h0 : F 0 = 0 := by simpa using homogeneous 0 (0 : V)
  by_cases hv : v = 0
  · simp [hv, h0]
  by_cases h : ∃ c : ℂ, w = c • v
  · obtain ⟨c, rfl⟩ := h
    rw [show v + c • v = (1 + c) • v by rw [add_smul, one_smul], homogeneous,
      homogeneous, add_mul, one_mul]
  have hw : w ≠ 0 := by
    intro hzero
    exact h ⟨0, by simp [hzero]⟩
  have h' : ¬∃ c : ℂ, v = c • w := by
    rintro ⟨c, hc⟩
    have hc₀ : c ≠ 0 := fun hz => hv (by simp [hc, hz])
    apply h
    exact ⟨c⁻¹, by rw [hc, smul_smul, inv_mul_cancel₀ hc₀, one_smul]⟩
  let f (t : ℂ) := F (v + t • w)
  let g (t : ℂ) := F (w + t • v)
  have hdiff {a b : V} (ha : a ≠ 0) (hab : ¬∃ c : ℂ, b = c • a) :
      Differentiable ℂ (fun t : ℂ => F (a + t • b)) := by
    apply differentiableOn_univ.mp
    apply hF.comp
    · apply Differentiable.differentiableOn
      fun_prop
    · intro t _
      exact affine_line_nonzero ha hab t
  have ht (t : ℂ) (hne : t ≠ 0) : g t = t ^ 1 * f t⁻¹ := by
    dsimp [f, g]
    rw [pow_one, ← homogeneous, smul_add, smul_smul, mul_inv_cancel₀ hne, one_smul, add_comm]
  obtain ⟨p, hp, hp₁, hpe⟩ :=
    entire_section_of_reciprocal_transition 1 (hdiff hv h) (hdiff hw h') ht
  have hp₀ := hpe (0 : ℂ)
  rw [← Polynomial.coeff_zero_eq_eval_zero] at hp₀
  have hp₀' : p.coeff 0 = F v := by
    change p.coeff 0 = F (v + (0 : ℂ) • w) at hp₀
    simpa only [zero_smul, add_zero] using hp₀
  have hpoly : p = C (F v) + C (F w) * X := by
    have e := p.as_sum_range_C_mul_X_pow' (n := 2) (by omega)
    simpa [Finset.sum_range_succ, hp₀', hp₁, g] using e
  simpa [f, hpoly] using (hpe 1).symm

/-- A holomorphic homogeneous numerator of fibre degree one is linear in the
fibre coordinates. Its holomorphicity is required on the punctured fibre. -/
def homogeneousHolomorphicLinear (F : V → ℂ) (hF : DifferentiableOn ℂ F ({0}ᶜ : Set V))
    (homogeneous : ∀ (c : ℂ) (v : V), F (c • v) = c * F v) : V →ₗ[ℂ] ℂ where
  toFun := F
  map_add' := homogeneousHolomorphic_add F hF homogeneous
  map_smul' c v := homogeneous c v

end Homogeneity

#print axioms entire_section_of_reciprocal_transition
#print axioms homogeneousHolomorphicLinear

end Mumford.Cubic
