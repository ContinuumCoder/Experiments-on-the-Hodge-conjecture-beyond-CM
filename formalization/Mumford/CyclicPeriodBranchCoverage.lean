import Mumford.CyclicPeriodBranchCharts

/-! The punctured analytic equations at finite branches split into the
one or two charts used to sum the branch residues. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic Filter Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem factor_of_root (n : ℕ) (z u y : ℂ) (hu : u ≠ 0) :
    y ^ n = z * u ^ n ↔ ∃! s : ℂ, s ^ n = z ∧ y = s * u := by
  constructor
  · intro h
    have hU : u^n ≠ 0 := pow_ne_zero _ hu
    refine ⟨y/u,⟨?_,(div_mul_cancel₀ y hu).symm⟩,?_⟩
    · rw [div_pow,h,mul_div_cancel_right₀ _ hU]
    · intro s hs
      rw [hs.2,mul_div_cancel_right₀ _ hu]
  · rintro ⟨s,⟨hs,rfl⟩,_⟩
    rw [mul_pow,hs]

/-- A simple branch has one analytic chart, with the displayed unique
inverse coordinate at every point of the local equation. -/
theorem simpleBranch_chart_iff (n : ℕ) (z u y : ℂ) (hu : u ≠ 0) :
    y ^ n = z * u ^ n ↔ ∃! s : ℂ, s ^ n = z ∧ y = s * u :=
  factor_of_root n z u y hu

private theorem doubleBranch_split (z u y : ℂ) :
    y ^ 6 = z ^ 2 * u ^ 6 ↔ y ^ 3 = z * u ^ 3 ∨ y ^ 3 = -(z * u ^ 3) := by
  have h : (y ^ 3 - z*u^3) * (y ^ 3 + z*u^3) = y ^ 6 - z ^ 2 * u ^ 6 := by ring
  rw [←sub_eq_zero,←h,mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg]

/-- The double Eisenstein branch has two analytic charts. On each sign
branch the inverse coordinate is unique. -/
theorem eisensteinDoubleBranch_charts_iff (z u y : ℂ) (hu : u ≠ 0) :
    y ^ 6 = z ^ 2 * u ^ 6 ↔
      (∃! s : ℂ, s ^ 3 = z ∧ y = s * u) ∨
      (∃! s : ℂ, s ^ 3 = z ∧ y = -(s * u)) := by
  rw [doubleBranch_split,factor_of_root 3 z u y hu]
  suffices h : y ^ 3 = -(z * u ^ 3) ↔ ∃! s : ℂ, s ^ 3 = z ∧ y = -(s * u) by rw [h]
  have hneg : (-y) ^ 3 = -(y ^ 3) := by ring
  rw [←neg_inj (a := y ^ 3),neg_neg,←hneg,factor_of_root 3 z u (-y) hu]
  simp only [neg_eq_iff_eq_neg]

/-- The two charts of the Eisenstein double branch are disjoint over the
punctured base disk. -/
theorem eisensteinDoubleBranch_charts_disjoint (z u y : ℂ) (hz : z ≠ 0) (hu : u ≠ 0)
    (hPos : ∃ s : ℂ, s ^ 3 = z ∧ y = s * u)
    (hNeg : ∃ s : ℂ, s ^ 3 = z ∧ y = -(s * u)) : False := by
  obtain ⟨s,hs,hy⟩ := hPos
  obtain ⟨t,ht,hy'⟩ := hNeg
  have h : y ^ 3 = z*u^3 := by rw [hy,mul_pow,hs]
  have h' : y ^ 3 = -(z*u^3) := by rw [hy']; linear_combination -(u^3) * ht
  have he : z*u^3 + z*u^3 = 0 := add_eq_zero_iff_eq_neg.mpr (h.symm.trans h')
  exact (mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) (mul_ne_zero hz (pow_ne_zero 3 hu)))
    (by linear_combination he)

/-- An analytic unit on the actual base disk gives the punctured finite
chart decomposition above each marked point. This also records the
covering degree and exponent from the actual cyclic equation. -/
theorem exists_finite_branch_chart_cover (b : CoverType) (p : IncidenceIndex → ℂ)
    (hp : Function.Injective p) (i : IncidenceIndex) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u (p i) ∧ u (p i) ≠ 0 ∧
      ∀ᶠ t in 𝓝 (p i), u t ≠ 0 ∧ ∀ y : ℂ,
      (y ^ b.coverDegree = (coverBranchPolynomial b p).eval t ↔
        if branchExponent b i = 1 then
          ∃! s : ℂ, s ^ ramificationIndex b i = t-p i ∧ y = s*u t
        else
          (∃! s : ℂ, s ^ ramificationIndex b i = t-p i ∧ y = s*u t) ∨
          (∃! s : ℂ, s ^ ramificationIndex b i = t-p i ∧ y = -(s*u t))) := by
  obtain ⟨u,hu,hu₀,hR⟩ := exists_analytic_nth_root_at (fun z => (localCoverFactor b p i).eval z) (p i)
    b.coverDegree (polynomial_eval_analyticAt _ _) (localCoverFactor_eval_ne_zero b p hp i)
    (Nat.pos_of_ne_zero b.coverDegree_ne_zero)
  have hN : ∀ᶠ t in 𝓝 (p i), u t ≠ 0 :=
    hu.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds hu₀)
  refine ⟨u,hu,hu₀,?_⟩
  filter_upwards [hR,hN] with t hRoot hUnit
  refine ⟨hUnit,?_⟩
  intro y
  rw [coverBranchPolynomial_at_branch b p i,eval_mul,eval_pow,eval_sub,eval_X,eval_C,←hRoot]
  cases b <;> cases i <;>
    norm_num [branchExponent,ramificationIndex,CoverType.coverDegree,CoverType.firstExponent]
  · exact simpleBranch_chart_iff _ _ _ _ hUnit
  · exact simpleBranch_chart_iff _ _ _ _ hUnit
  · exact eisensteinDoubleBranch_charts_iff _ _ _ hUnit
  · exact simpleBranch_chart_iff _ _ _ _ hUnit

#print axioms simpleBranch_chart_iff
#print axioms eisensteinDoubleBranch_charts_iff
#print axioms eisensteinDoubleBranch_charts_disjoint
#print axioms exists_finite_branch_chart_cover

end

end Mumford.CyclicPeriodField
