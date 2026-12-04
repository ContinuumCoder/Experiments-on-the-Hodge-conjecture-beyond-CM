import Mathlib

/-!
# Critical-value certificates for the Newton faces in Lemma 2.2

The quartics and cubics below are the two columns of the manuscript's table.
Instead of trusting a computed resultant, we check identities which give each
cubic's critical-value property and Bézout certificates for the reflected pairs.
The resulting edge and triangle tests hold over any extension of the residue
field, as required for the nonvanishing checks at the two points.
-/

namespace Mumford.Cubic

open Polynomial

noncomputable section

def phi0p : (ZMod 19)[X] := X ^ 4 - 9 * X ^ 3 + 3 * X ^ 2 + 7 * X
def phi0q : (ZMod 19)[X] := -9 * X ^ 4 + 6 * X ^ 3 + 9 * X ^ 2 - 4 * X
def phi0r : (ZMod 19)[X] := 3 * X ^ 4 + 4 * X ^ 3 - 5 * X ^ 2

def value0p : (ZMod 19)[X] := X ^ 3 + 6 * X ^ 2 - 5 * X - 1
def value0q : (ZMod 19)[X] := X ^ 3 + X ^ 2 - 4 * X - 6
def value0r : (ZMod 19)[X] := X ^ 3 + 7 * X ^ 2

def phi1p : (ZMod 13)[X] := 5 * X ^ 4 + 6 * X ^ 3 + 4 * X ^ 2 + 5 * X
def phi1q : (ZMod 13)[X] := 2 * X ^ 4 + 5 * X ^ 2
def phi1r : (ZMod 13)[X] := X ^ 4 - X ^ 3 + 2 * X ^ 2 + 5 * X

def value1p : (ZMod 13)[X] := X ^ 3 + 5 * X ^ 2 + 4 * X + 6
def value1q : (ZMod 13)[X] := X ^ 3 + 3 * X ^ 2 - X
def value1r : (ZMod 13)[X] := X ^ 3 + 5 * X ^ 2 + 4 * X - 2

theorem phi0p_critical_values : phi0p.derivative ∣ value0p.comp phi0p := by
  have h : (19 : (ZMod 19)[X]) = 0 := CharP.cast_eq_zero _ 19
  refine ⟨5 * X ^ 9 + 8 * X ^ 8 + 5 * X ^ 7 - 5 * X ^ 6 - 2 * X ^ 5 - 2 * X ^ 4 -
    2 * X ^ 3 + X ^ 2 - X + 8, ?_⟩
  simp [phi0p, value0p, derivative_add, derivative_sub, derivative_mul, derivative_pow, C_ofNat]
  linear_combination (-X ^ 12 + 4 * X ^ 11 + 22 * X ^ 10 - 42 * X ^ 9 + 9 * X ^ 8 +
    75 * X ^ 7 - 23 * X ^ 6 - 74 * X ^ 5 - 11 * X ^ 4 + 31 * X ^ 3 + 26 * X ^ 2 -
    4 * X - 3) * h

theorem phi0q_critical_values : phi0q.derivative ∣ value0q.comp phi0q := by
  have h : (19 : (ZMod 19)[X]) = 0 := CharP.cast_eq_zero _ 19
  refine ⟨6 * X ^ 9 - 9 * X ^ 8 - 2 * X ^ 7 + 4 * X ^ 6 + 7 * X ^ 5 - 2 * X ^ 4 -
    X ^ 3 - 2 * X ^ 2 - 2 * X - 8, ?_⟩
  simp [phi0q, value0q, derivative_add, derivative_sub, derivative_mul, derivative_pow, C_ofNat]
  linear_combination (-27 * X ^ 12 + 54 * X ^ 11 + 63 * X ^ 10 - 174 * X ^ 9 + 18 * X ^ 8 +
    136 * X ^ 7 - 65 * X ^ 6 - 26 * X ^ 5 + 25 * X ^ 4 - 20 * X ^ 3 + 8 * X ^ 2 +
    8 * X - 2) * h

theorem phi0r_critical_values : phi0r.derivative ∣ value0r.comp phi0r := by
  have h : (19 : (ZMod 19)[X]) = 0 := CharP.cast_eq_zero _ 19
  refine ⟨7 * X ^ 9 + 2 * X ^ 8 + 3 * X ^ 7 - 7 * X ^ 6 + 4 * X ^ 5 + 7 * X ^ 4 -
    8 * X ^ 3, ?_⟩
  simp [phi0r, value0r, derivative_add, derivative_sub, derivative_mul, derivative_pow, C_ofNat]
  linear_combination (-3 * X ^ 12 + X ^ 10 - 12 * X ^ 9 + 6 * X ^ 8 +
    14 * X ^ 7 - 9 * X ^ 6 - 6 * X ^ 5 + 5 * X ^ 4) * h

theorem phi1p_critical_values : phi1p.derivative ∣ value1p.comp phi1p := by
  have h : (13 : (ZMod 13)[X]) = 0 := CharP.cast_eq_zero _ 13
  refine ⟨3 * X ^ 9 - X ^ 8 + 4 * X ^ 7 - 6 * X ^ 6 - 6 * X ^ 5 - 3 * X ^ 4 +
    X ^ 3 + X ^ 2 - 4, ?_⟩
  simp [phi1p, value1p, derivative_add, derivative_mul, derivative_pow, C_ofNat]
  linear_combination (5 * X ^ 12 + 32 * X ^ 11 + 58 * X ^ 10 + 104 * X ^ 9 + 146 * X ^ 8 +
    148 * X ^ 7 + 127 * X ^ 6 + 92 * X ^ 5 + 53 * X ^ 4 + 32 * X ^ 3 + 16 * X ^ 2 +
    4 * X + 2) * h

theorem phi1q_critical_values : phi1q.derivative ∣ value1q.comp phi1q := by
  have h : (13 : (ZMod 13)[X]) = 0 := CharP.cast_eq_zero _ 13
  refine ⟨X ^ 9 + 3 * X ^ 7 - 3 * X ^ 5 - 4 * X ^ 3 + 6 * X, ?_⟩
  simp [phi1q, value1q, derivative_add, derivative_mul, derivative_pow, C_ofNat]
  linear_combination (2 * X ^ 10 + 12 * X ^ 8 + 19 * X ^ 6 + 5 * X ^ 4 - 5 * X ^ 2) * h

theorem phi1r_critical_values : phi1r.derivative ∣ value1r.comp phi1r := by
  have h : (13 : (ZMod 13)[X]) = 0 := CharP.cast_eq_zero _ 13
  refine ⟨-3 * X ^ 9 - 3 * X ^ 8 + 3 * X ^ 7 + 3 * X ^ 6 - 2 * X ^ 5 + 5 * X ^ 4 +
    X ^ 3 + 2 * X ^ 2 - 4 * X - 3, ?_⟩
  simp [phi1r, value1r, derivative_add, derivative_sub, derivative_mul, derivative_pow, C_ofNat]
  linear_combination (X ^ 12 + 2 * X ^ 9 + X ^ 8 + 4 * X ^ 6 + 9 * X ^ 4 + 16 * X ^ 3 +
    10 * X ^ 2 + 4 * X + 1) * h

theorem value0p_at_neg_delta : value0p.eval (-17) = 2 := by
  simpa [value0p] using
    (by decide : (-17 : ZMod 19) ^ 3 + 6 * (-17) ^ 2 - 5 * (-17) - 1 = 2)

theorem value0q_at_neg_delta : value0q.eval (-17) = 17 := by
  simpa [value0q] using
    (by decide : (-17 : ZMod 19) ^ 3 + (-17) ^ 2 - 4 * (-17) - 6 = 17)

theorem value0r_at_neg_delta : value0r.eval (-17) = 17 := by
  simpa [value0r] using (by decide : (-17 : ZMod 19) ^ 3 + 7 * (-17) ^ 2 = 17)

theorem value1p_at_neg_delta : value1p.eval (-6) = 11 := by
  simpa [value1p] using
    (by decide : (-6 : ZMod 13) ^ 3 + 5 * (-6) ^ 2 + 4 * (-6) + 6 = 11)

theorem value1q_at_neg_delta : value1q.eval (-6) = 2 := by
  simpa [value1q] using (by decide : (-6 : ZMod 13) ^ 3 + 3 * (-6) ^ 2 - (-6) = 2)

theorem value1r_at_neg_delta : value1r.eval (-6) = 3 := by
  simpa [value1r] using
    (by decide : (-6 : ZMod 13) ^ 3 + 5 * (-6) ^ 2 + 4 * (-6) - 2 = 3)

theorem values0pq_coprime : IsCoprime value0p (value0q.comp (-17 - X)) := by
  have h : (19 : (ZMod 19)[X]) = 0 := CharP.cast_eq_zero _ 19
  refine ⟨9 * X ^ 2 + X + 3, 9 * X ^ 2 + 4 * X - 2, ?_⟩
  simp [value0p, value0q]
  linear_combination (-21 * X ^ 4 - 405 * X ^ 3 - 2330 * X ^ 2 - 874 * X + 480) * h

theorem values0pr_coprime : IsCoprime value0p (value0r.comp (-17 - X)) := by
  have h : (19 : (ZMod 19)[X]) = 0 := CharP.cast_eq_zero _ 19
  refine ⟨-4 * X ^ 2 - 6 * X, -4 * X ^ 2 - 6 * X + 9, ?_⟩
  simp [value0p, value0r]
  linear_combination (8 * X ^ 4 + 145 * X ^ 3 + 788 * X ^ 2 + 615 * X - 1369) * h

theorem values0qr_coprime : IsCoprime value0q (value0r.comp (-17 - X)) := by
  have h : (19 : (ZMod 19)[X]) = 0 := CharP.cast_eq_zero _ 19
  refine ⟨-3 * X ^ 2 + 9 * X + 3, -3 * X ^ 2 + 5 * X, ?_⟩
  simp [value0q, value0r]
  linear_combination (7 * X ^ 4 + 89 * X ^ 3 + 290 * X ^ 2 - 764 * X - 1) * h

theorem values1pq_coprime : IsCoprime value1p (value1q.comp (-6 - X)) := by
  have h : (13 : (ZMod 13)[X]) = 0 := CharP.cast_eq_zero _ 13
  refine ⟨-4 * X ^ 2 - X + 1, 4 - 4 * X ^ 2, ?_⟩
  simp [value1p, value1q]
  linear_combination (3 * X ^ 4 + 20 * X ^ 3 + 25 * X ^ 2 - 22 * X - 31) * h

theorem values1pr_coprime : IsCoprime value1p (value1r.comp (-6 - X)) := by
  have h : (13 : (ZMod 13)[X]) = 0 := CharP.cast_eq_zero _ 13
  refine ⟨X ^ 2 + 6, X ^ 2 + 5 * X - 3, ?_⟩
  simp [value1p, value1r]
  linear_combination (-X ^ 4 - 8 * X ^ 3 - 19 * X ^ 2 - 10 * X + 17) * h

theorem values1qr_coprime : IsCoprime value1q (value1r.comp (-6 - X)) := by
  have h : (13 : (ZMod 13)[X]) = 0 := CharP.cast_eq_zero _ 13
  refine ⟨-6 * X ^ 2 + 3 * X - 6, -6 * X ^ 2 - 2 * X - 4, ?_⟩
  simp [value1q, value1r]
  linear_combination (5 * X ^ 4 + 27 * X ^ 3 + 39 * X ^ 2 + 26 * X + 19) * h

section Extension

variable {F E : Type*} [Field F] [Field E] (i : F →+* E)

theorem vanishing_critical_value {f R : F[X]} (hR : f.derivative ∣ R.comp f) {u : E}
    (hu : (f.derivative.map i).eval u = 0) : (R.map i).eval ((f.map i).eval u) = 0 := by
  obtain ⟨q, hq⟩ := hR
  have he := congrArg (fun p : F[X] => (p.map i).eval u) hq
  simpa [Polynomial.map_comp, hu] using he

theorem no_edge_critical_zero {f R : F[X]} {δ : F} (hR : f.derivative ∣ R.comp f)
    (hδ : R.eval (-δ) ≠ 0) {u : E} (hu : (f.derivative.map i).eval u = 0) :
    i δ + (f.map i).eval u ≠ 0 := by
  intro h
  have hval : (f.map i).eval u = i (-δ) := by
    rw [map_neg]
    linear_combination h
  have hc := vanishing_critical_value i hR hu
  rw [hval, Polynomial.eval_map_apply] at hc
  exact hδ (i.injective (hc.trans (map_zero i).symm))

theorem no_triangle_critical_zero {f g R S : F[X]} {δ : F}
    (hR : f.derivative ∣ R.comp f) (hS : g.derivative ∣ S.comp g)
    (hRS : IsCoprime R (S.comp (C (-δ) - X))) {u v : E}
    (hu : (f.derivative.map i).eval u = 0) (hv : (g.derivative.map i).eval v = 0) :
    i δ + (f.map i).eval u + (g.map i).eval v ≠ 0 := by
  intro h
  have hv_val : i (-δ) - (f.map i).eval u = (g.map i).eval v := by
    rw [map_neg]
    linear_combination -h
  obtain ⟨a, b, hab⟩ := hRS
  have he := congrArg (fun p : F[X] => (p.map i).eval ((f.map i).eval u)) hab
  have hR' := vanishing_critical_value i hR hu
  have hS' := vanishing_critical_value i hS hv
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_comp,
    Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X, Polynomial.map_one,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one] at he
  rw [hR', hv_val, hS', mul_zero, mul_zero, add_zero] at he
  exact zero_ne_one he

end Extension

end

end Mumford.Cubic
