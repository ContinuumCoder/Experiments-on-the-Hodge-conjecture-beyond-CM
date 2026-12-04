import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic

/-! # The marked period at the split real place

The diagonal binary Hermitian form of §3 has opposite signs at the split
place. A positive line has the explicit negative orthogonal line below.
Their determinant is the positive self-pairing of the marked vector.
-/

namespace Mumford.BinaryPeriod

noncomputable section

def metric (a b : ℝ) (x : ℂ × ℂ) : ℝ := a * Complex.normSq x.1 + b * Complex.normSq x.2

def pairing (a b : ℝ) (x y : ℂ × ℂ) : ℂ :=
  (a : ℂ) * x.1 * star y.1 + (b : ℂ) * x.2 * star y.2

def orthogonalVector (a b : ℝ) (x : ℂ × ℂ) : ℂ × ℂ :=
  (-(b : ℂ) * star x.2, (a : ℂ) * star x.1)

theorem pairing_orthogonalVector (a b : ℝ) (x : ℂ × ℂ) :
    pairing a b x (orthogonalVector a b x) = 0 := by
  simp [pairing, orthogonalVector]
  ring

theorem pairing_conjugate_swap (a b : ℝ) (x y : ℂ × ℂ) :
    pairing (-a) (-b) (star x.1, star x.2) (star y.1, star y.2) = -pairing a b y x := by
  simp [pairing]
  ring

theorem pairing_orthogonal_lines (a b : ℝ) (x u v : ℂ × ℂ)
    (hu : u ∈ ℂ ∙ x) (hv : v ∈ ℂ ∙ orthogonalVector a b x) : pairing a b u v = 0 := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hv
  calc
    pairing a b (c • x) (d • orthogonalVector a b x) = c * star d * pairing a b x (orthogonalVector a b x) := by
      simp [pairing, smul_eq_mul]
      ring
    _ = 0 := by rw [pairing_orthogonalVector, mul_zero]

theorem metric_orthogonalVector (a b : ℝ) (x : ℂ × ℂ) :
    metric a b (orthogonalVector a b x) = (a * b) * metric a b x := by
  simp [metric, orthogonalVector, Complex.normSq_mul, Complex.normSq_ofReal]
  ring

theorem metric_conjugate (a b : ℝ) (x : ℂ × ℂ) :
    metric (-a) (-b) (star x.1, star x.2) = -metric a b x := by
  simp [metric, neg_mul]
  ring

theorem metric_negative_definite (a b : ℝ) (ha : a < 0) (hb : b < 0) (x : ℂ × ℂ)
    (hx : x ≠ 0) : metric a b x < 0 := by
  have h₁ := mul_nonpos_of_nonpos_of_nonneg ha.le (Complex.normSq_nonneg x.1)
  have h₂ := mul_nonpos_of_nonpos_of_nonneg hb.le (Complex.normSq_nonneg x.2)
  rcases or_iff_not_imp_left.mpr (fun (h : ¬ x.1 ≠ 0) h' => hx (Prod.ext (by simpa using h) h')) with h | h
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos ha (Complex.normSq_pos.mpr h)) h₂
  · exact add_neg_of_nonpos_of_neg h₁ (mul_neg_of_neg_of_pos hb (Complex.normSq_pos.mpr h))

theorem determinant_orthogonalVector (a b : ℝ) (x : ℂ × ℂ) :
    x.1 * (orthogonalVector a b x).2 - x.2 * (orthogonalVector a b x).1 = (metric a b x : ℂ) := by
  have h (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := Complex.mul_conj z
  simp only [orthogonalVector, metric, Complex.ofReal_add, Complex.ofReal_mul]
  linear_combination (a : ℂ) * h x.1 + (b : ℂ) * h x.2

theorem metric_smul (a b : ℝ) (z : ℂ) (x : ℂ × ℂ) :
    metric a b (z • x) = Complex.normSq z * metric a b x := by
  simp [metric, Complex.normSq_mul, smul_eq_mul]
  ring

theorem metric_positive_on_line (a b : ℝ) (x : ℂ × ℂ) (hx : 0 < metric a b x)
    (u : ℂ × ℂ) (hu : u ∈ ℂ ∙ x) (hn : u ≠ 0) : 0 < metric a b u := by
  obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hz : z ≠ 0 := by rintro rfl; exact hn (zero_smul _ _)
  rw [metric_smul]
  exact mul_pos (Complex.normSq_pos.mpr hz) hx

theorem metric_negative_on_orthogonal_line (a b : ℝ) (hab : a * b < 0) (x : ℂ × ℂ)
    (hx : 0 < metric a b x) (u : ℂ × ℂ) (hu : u ∈ ℂ ∙ orthogonalVector a b x)
    (hn : u ≠ 0) : metric a b u < 0 := by
  obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hz : z ≠ 0 := by rintro rfl; exact hn (zero_smul _ _)
  rw [metric_smul, metric_orthogonalVector]
  exact mul_neg_of_pos_of_neg (Complex.normSq_pos.mpr hz) (mul_neg_of_neg_of_pos hab hx)

/-- The positive line and its Hermitian orthogonal line decompose the
binary standard at any chosen point of the split period domain. -/
theorem isCompl_orthogonal_line (a b : ℝ) (x : ℂ × ℂ) (hx : 0 < metric a b x) :
    IsCompl (ℂ ∙ x) (ℂ ∙ orthogonalVector a b x) := by
  let y := orthogonalVector a b x
  let d := x.1 * y.2 - x.2 * y.1
  have hd : d ≠ 0 := by
    change x.1 * y.2 - x.2 * y.1 ≠ 0
    rw [determinant_orthogonalVector]
    exact Complex.ofReal_ne_zero.mpr hx.ne'
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩
  · intro u hu hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨e, he⟩ := Submodule.mem_span_singleton.mp hv
    have h₁ : e * y.1 = c * x.1 := congrArg Prod.fst he
    have h₂ : e * y.2 = c * x.2 := congrArg Prod.snd he
    have hc : c * d = 0 := by
      dsimp [d]
      linear_combination -y.2 * h₁ + y.1 * h₂
    rw [(mul_eq_zero.mp hc).resolve_right hd, zero_smul]
  · apply top_unique
    intro u _
    let c := (u.1 * y.2 - u.2 * y.1) / d
    let e := (x.1 * u.2 - x.2 * u.1) / d
    refine Submodule.mem_sup.mpr ⟨c • x, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x),
      e • y, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y), ?_⟩
    apply Prod.ext
    · change c * x.1 + e * y.1 = u.1
      dsimp [c, e]
      field_simp [hd]
      dsimp [d]
      ring
    · change c * x.2 + e * y.2 = u.2
      dsimp [c, e]
      field_simp [hd]
      dsimp [d]
      ring

end

end Mumford.BinaryPeriod
