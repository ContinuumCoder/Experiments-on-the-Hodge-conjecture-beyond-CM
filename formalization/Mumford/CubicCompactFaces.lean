import Mumford.CubicFacePolynomials
import Mumford.CubicNewtonNondegeneracy

/-!
# Nondegeneracy of the compact Newton faces

The vertices are the monomials `z², pqr, t⁴, p⁴, q⁴, r⁴`. Each remaining
monomial is on one of the segments from an axis fourth power to `t⁴`.
Positive weights describe the compact supporting faces. The proof follows
the manuscript's separation into the faces containing `z²`, those
containing `pqr`, and the quartic faces.
-/

namespace Mumford.Cubic

open Polynomial

noncomputable section

local notation "𝕏" => MvPolynomial.X
local notation "𝒞" => MvPolynomial.C
local notation "∂" => MvPolynomial.pderiv

instance : Fintype NewtonAxis := by
  classical
  exact ⟨{.p, .q, .r}, by intro a; cases a <;> simp⟩

private theorem sum_axes {A : Type*} [AddCommMonoid A] (f : NewtonAxis → A) :
    ∑ a, f a = f .p + f .q + f .r := by
  classical
  have h : (Finset.univ : Finset NewtonAxis) = {.p, .q, .r} := by
    ext a
    cases a <;> simp
  rw [h]
  simp [add_assoc]

variable {K : Type*} [Field K]

def cubicWeight (w : NewtonVariable → ℝ) : ℝ := w .p + w .q + w .r

def SelectAxis (w : NewtonVariable → ℝ) (m : ℝ) (a : NewtonAxis) : Prop :=
  4 * w a.coordinate = m

local instance (w : NewtonVariable → ℝ) (m : ℝ) (a : NewtonAxis) :
    Decidable (SelectAxis w m a) :=
  Classical.propDecidable _

/-- A positive supporting weight and its minimum on the six vertices. -/
structure NewtonSupportingWeight (w : NewtonVariable → ℝ) (m : ℝ) : Prop where
  positive : 0 < m
  zMin : m ≤ 2 * w .z
  cubicMin : m ≤ cubicWeight w
  tMin : m ≤ 4 * w .t
  axisMin : ∀ a : NewtonAxis, m ≤ 4 * w a.coordinate
  attained : 2 * w .z = m ∨ cubicWeight w = m ∨ 4 * w .t = m ∨ ∃ a, SelectAxis w m a

theorem NewtonSupportingWeight.axis_term_weight_eq {w : NewtonVariable → ℝ} {m : ℝ}
    (h : NewtonSupportingWeight w m) (a : NewtonAxis) {n : ℕ} (hn : 1 ≤ n) (hn' : n ≤ 4) :
    (n : ℝ) * w a.coordinate + ((4 - n : ℕ) : ℝ) * w .t = m ↔
      SelectAxis w m a ∧ (n = 4 ∨ 4 * w .t = m) := by
  have ha := h.axisMin a
  have ht := h.tMin
  unfold SelectAxis
  interval_cases n <;> norm_num
  all_goals
    constructor
    · intro he
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨ha', ht'⟩
      linarith

def axisFace (f : NewtonAxis → K[X]) (w : NewtonVariable → ℝ) (m : ℝ) (a : NewtonAxis) :
    MvPolynomial NewtonVariable K := by
  classical
  exact if SelectAxis w m a then
    if 4 * w .t = m then axisQuartic a (f a) else 𝒞 ((f a).coeff 4) * 𝕏 a.coordinate ^ 4
    else 0

def cubicFaceMonomial (κ : K) : MvPolynomial NewtonVariable K :=
  𝒞 κ * 𝕏 .p * 𝕏 .q * 𝕏 .r

/-- The face polynomial selected by the minimum of the positive weight. -/
def compactInitialFace (κ δ : K) (f : NewtonAxis → K[X]) (w : NewtonVariable → ℝ) (m : ℝ) :
    MvPolynomial NewtonVariable K := by
  classical
  exact (if 2 * w .z = m then 𝕏 .z ^ 2 else 0) +
    (if cubicWeight w = m then cubicFaceMonomial κ else 0) +
    (if 4 * w .t = m then 𝒞 δ * 𝕏 .t ^ 4 else 0) + ∑ a, axisFace f w m a

@[simp] private theorem axisFace_pderiv_z
    (f : NewtonAxis → K[X]) (w : NewtonVariable → ℝ) (m : ℝ) (a : NewtonAxis) :
    ∂ .z (axisFace f w m a) = 0 := by
  classical
  by_cases ha : SelectAxis w m a <;> by_cases ht : 4 * w .t = m <;>
    simp [axisFace, ha, ht, smul_eq_mul]

private theorem axisFace_pderiv_other
    (f : NewtonAxis → K[X]) (w : NewtonVariable → ℝ) (m : ℝ) {a b : NewtonAxis} (hab : a ≠ b) :
    ∂ a.coordinate (axisFace f w m b) = 0 := by
  have h : b.coordinate ≠ a.coordinate := fun e => hab (NewtonAxis.coordinate_injective e.symm)
  classical
  by_cases hb : SelectAxis w m b <;> by_cases ht : 4 * w .t = m <;>
    simp [axisFace, hb, ht, axisQuartic_pderiv_other hab, h, smul_eq_mul]

private theorem axisFace_sum_pderiv
    (f : NewtonAxis → K[X]) (w : NewtonVariable → ℝ) (m : ℝ) (a : NewtonAxis) :
    ∂ a.coordinate (∑ b, axisFace f w m b) = ∂ a.coordinate (axisFace f w m a) := by
  classical
  rw [map_sum]
  exact Finset.sum_eq_single a
    (fun b _ he => axisFace_pderiv_other f w m (Ne.symm he)) (by simp)

private theorem cubicFaceMonomial_partial_ne_zero (κ : K) (hκ : κ ≠ 0) (a : NewtonAxis)
    (x : NewtonVariable → K) (hx : ∀ j, x j ≠ 0) :
    MvPolynomial.eval x (∂ a.coordinate (cubicFaceMonomial κ)) ≠ 0 := by
  cases a <;> simp [cubicFaceMonomial, NewtonAxis.coordinate, smul_eq_mul, hκ, hx]

/-- Conditions supplied by the characteristic-zero edge and triangle tests. -/
structure QuarticFaceTests (δ : K) (f : NewtonAxis → K[X]) : Prop where
  delta_ne_zero : δ ≠ 0
  degree : ∀ a, (f a).natDegree = 4
  const : ∀ a, (f a).coeff 0 = 0
  edge : ∀ a u, (f a).derivative.eval u = 0 → δ + (f a).eval u ≠ 0
  triangle : ∀ (a : NewtonAxisPair) u v,
    (f a.first).derivative.eval u = 0 → (f a.second).derivative.eval v = 0 →
      δ + (f a.first).eval u + (f a.second).eval v ≠ 0

private theorem normalized_quartic_face_no_critical_zero
    {δ : K} {f : NewtonAxis → K[X]} {w : NewtonVariable → ℝ} {m : ℝ}
    (hw : NewtonSupportingWeight w m) (test : QuarticFaceTests δ f)
    (x : NewtonAxis → K)
    (hd : ∀ a, SelectAxis w m a → (f a).derivative.eval (x a) = 0) :
    δ + (∑ a, if SelectAxis w m a then (f a).eval (x a) else 0) ≠ 0 := by
  intro h
  rw [sum_axes] at h
  by_cases hp : SelectAxis w m .p <;> by_cases hq : SelectAxis w m .q <;>
    by_cases hr : SelectAxis w m .r
  · have hb := hw.cubicMin
    simp [SelectAxis, NewtonAxis.coordinate] at hp hq hr
    unfold cubicWeight at hb
    linarith [hw.positive]
  · exact test.triangle .pq _ _ (hd .p hp) (hd .q hq)
      (by simpa [hp, hq, hr, NewtonAxisPair.first, NewtonAxisPair.second, ← add_assoc] using h)
  · exact test.triangle .pr _ _ (hd .p hp) (hd .r hr)
      (by simpa [hp, hq, hr, NewtonAxisPair.first, NewtonAxisPair.second, ← add_assoc] using h)
  · exact test.edge .p _ (hd .p hp) (by simpa [hp, hq, hr] using h)
  · exact test.triangle .qr _ _ (hd .q hq) (hd .r hr)
      (by simpa [hp, hq, hr, NewtonAxisPair.first, NewtonAxisPair.second, ← add_assoc] using h)
  · exact test.edge .q _ (hd .q hq) (by simpa [hp, hq, hr] using h)
  · exact test.edge .r _ (hd .r hr) (by simpa [hp, hq, hr] using h)
  · exact test.delta_ne_zero (by simpa [hp, hq, hr] using h)

section CharacteristicZero

variable [CharZero K]

theorem compactInitialFace_has_nonzero_partial
    {κ δ : K} {f : NewtonAxis → K[X]} {w : NewtonVariable → ℝ} {m : ℝ}
    (hκ : κ ≠ 0) (test : QuarticFaceTests δ f) (hw : NewtonSupportingWeight w m)
    (x : NewtonVariable → K) (hx : ∀ j, x j ≠ 0) :
    ∃ j, MvPolynomial.eval x (∂ j (compactInitialFace κ δ f w m)) ≠ 0 := by
  classical
  by_contra! hgrad
  by_cases hz : 2 * w .z = m
  · have h := hgrad .z
    by_cases hc' : cubicWeight w = m <;> by_cases ht' : 4 * w .t = m <;>
      simp [compactInitialFace, hz, hc', ht', cubicFaceMonomial, smul_eq_mul] at h <;>
      exact hx .z h
  by_cases hc : cubicWeight w = m
  · have haa : ∃ a : NewtonAxis, ¬ SelectAxis w m a := by
      by_contra! H
      have hp := H .p
      have hq := H .q
      have hr := H .r
      simp [SelectAxis, NewtonAxis.coordinate] at hp hq hr
      unfold cubicWeight at hc
      linarith [hw.positive]
    obtain ⟨a, ha⟩ := haa
    have he := hgrad a.coordinate
    simp only [compactInitialFace, ite_eq_right hz, ite_eq_left hc, zero_add, map_add] at he
    rw [axisFace_sum_pderiv, axisFace, ite_eq_right ha] at he
    by_cases ht' : 4 * w .t = m <;> simp [ht', smul_eq_mul] at he <;>
      exact cubicFaceMonomial_partial_ne_zero κ hκ a x hx he
  by_cases ht : 4 * w .t = m
  · have he : (compactInitialFace κ δ f w m).IsHomogeneous 4 := by
      simp only [compactInitialFace, ite_eq_right hz, ite_eq_right hc, ite_eq_left ht, zero_add]
      apply (MvPolynomial.isHomogeneous_C_mul_X_pow _ _ _).add
      apply MvPolynomial.IsHomogeneous.sum
      intro a _
      by_cases ha : SelectAxis w m a <;>
        simp [axisFace, ha, ht, axisQuartic_homogeneous, MvPolynomial.isHomogeneous_zero]
    have hval := eval_eq_zero_of_homogeneous_pderiv_eq_zero he x hgrad
    have hd (a : NewtonAxis) (ha : SelectAxis w m a) :
        (f a).derivative.eval (x a.coordinate / x .t) = 0 := by
      have hp := hgrad a.coordinate
      simp only [compactInitialFace, ite_eq_right hz, ite_eq_right hc, ite_eq_left ht,
        zero_add, map_add, axisFace_sum_pderiv] at hp
      rw [axisFace, ite_eq_left ha, ite_eq_left ht] at hp
      have he0 : ∂ a.coordinate (𝒞 δ * (𝕏 .t : MvPolynomial NewtonVariable K) ^ 4) = 0 := by
        simp [smul_eq_mul]
      rw [he0, map_zero, zero_add,
        axisQuartic_pderiv_eval a (test.degree a).le (test.const a) x (hx .t)] at hp
      exact (mul_eq_zero.mp hp).resolve_left (pow_ne_zero _ (hx .t))
    have heval : MvPolynomial.eval x (compactInitialFace κ δ f w m) =
        x .t ^ 4 * (δ + ∑ a, if SelectAxis w m a then (f a).eval (x a.coordinate / x .t) else 0) := by
      simp only [compactInitialFace, ite_eq_right hz, ite_eq_right hc, ite_eq_left ht, zero_add, map_add,
        MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_pow, MvPolynomial.eval_X,
        MvPolynomial.eval_sum, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro a _
        by_cases ha : SelectAxis w m a <;>
          simp [axisFace, ha, ht, axisQuartic_eval a (test.degree a).le (test.const a) x (hx .t)]
    rw [heval] at hval
    exact normalized_quartic_face_no_critical_zero hw test (fun a => x a.coordinate / x .t)
      hd ((mul_eq_zero.mp hval).resolve_left (pow_ne_zero _ (hx .t)))
  · have h_some : ∃ a : NewtonAxis, SelectAxis w m a := by
      rcases hw.attained with hz' | hc' | ht' | ha
      · exact False.elim (hz hz')
      · exact False.elim (hc hc')
      · exact False.elim (ht ht')
      · exact ha
    obtain ⟨a, ha⟩ := h_some
    have h := hgrad a.coordinate
    have hd := test.degree a
    have hlead : (f a).coeff 4 ≠ 0 := by
      rw [← hd, coeff_natDegree, ne_eq, leadingCoeff_eq_zero]
      intro hz
      simp [hz] at hd
    simp only [compactInitialFace, ite_eq_right hz, ite_eq_right hc, ite_eq_right ht, zero_add,
      axisFace_sum_pderiv] at h
    simp [axisFace, ha, ht, smul_eq_mul] at h
    exact h.elim hlead (hx a.coordinate)

theorem compactInitialFace_o0_has_nonzero_partial
    {w : NewtonVariable → ℝ} {m : ℝ} (hw : NewtonSupportingWeight w m)
    (x : NewtonVariable → K) (hx : ∀ j, x j ≠ 0) :
    ∃ j, MvPolynomial.eval x (∂ j (compactInitialFace (-1 / 6) (delta0 K) (edge0 K) w m)) ≠ 0 :=
  compactInitialFace_has_nonzero_partial (by norm_num)
    ⟨delta0_ne_zero, edge0_natDegree K, edge0_coeff_zero,
      fun a _ => edge0_no_critical_zero a, fun a _ _ => triangle0_no_critical_zero a⟩ hw x hx

theorem compactInitialFace_o1_has_nonzero_partial
    {w : NewtonVariable → ℝ} {m : ℝ} (hw : NewtonSupportingWeight w m)
    (x : NewtonVariable → K) (hx : ∀ j, x j ≠ 0) :
    ∃ j, MvPolynomial.eval x (∂ j (compactInitialFace (4 / 3) (delta1 K) (edge1 K) w m)) ≠ 0 :=
  compactInitialFace_has_nonzero_partial (by norm_num)
    ⟨delta1_ne_zero, edge1_natDegree K, edge1_coeff_zero,
      fun a _ => edge1_no_critical_zero a, fun a _ _ => triangle1_no_critical_zero a⟩ hw x hx

end CharacteristicZero

end

end Mumford.Cubic
