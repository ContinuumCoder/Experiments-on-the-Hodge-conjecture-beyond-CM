import Mathlib

/-!
# Critical-value resultants and reduction of the Newton-face tests

The critical-value polynomial uses the Sylvester resultant of the derivative
and the equation for a prescribed value. The degrees three and four are
fixed in the determinant, so the construction commutes with specialization.
-/

namespace Mumford.Cubic

open Polynomial

noncomputable section

section Resultant

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The resultant in the variable of `f`, with the value as a new variable. -/
def criticalValueResultant (f : R[X]) : R[X] :=
  resultant (f.derivative.map C) (C X - f.map C) 3 4

theorem criticalValueResultant_map (i : R →+* S) (f : R[X]) :
    (criticalValueResultant f).map i = criticalValueResultant (f.map i) := by
  let a := f.derivative.map (C : R →+* R[X])
  let b := C (X : R[X]) - f.map C
  let φ := mapRingHom i
  have hmap (p : R[X]) : (p.map C).map (mapRingHom i) = (p.map i).map C := by
    rw [map_map, map_map, mapRingHom_comp_C]
  have hvalue : (C (X : R[X]) - f.map C).map (mapRingHom i) =
      C (X : S[X]) - (f.map i).map C := by
    rw [Polynomial.map_sub, Polynomial.map_C, hmap]
    rw [show (mapRingHom i) (X : R[X]) = X from map_X i]
  have ha : a.map φ = (f.map i).derivative.map C := by
    change (f.derivative.map C).map (mapRingHom i) = _
    rw [hmap,derivative_map]
  unfold criticalValueResultant
  calc
    (resultant a b 3 4).map i = resultant (a.map φ) (b.map φ) 3 4 := by
      simpa only [φ, coe_mapRingHom] using (resultant_map_map a b 3 4 φ).symm
    _ = _ := congrArg₂ (fun u v : S[X][X] => resultant u v 3 4) ha hvalue

theorem criticalValueResultant_eval (f : R[X]) (v : R) :
    (criticalValueResultant f).eval v = resultant f.derivative (C v - f) 3 4 := by
  let a := f.derivative.map (C : R →+* R[X])
  let b := C (X : R[X]) - f.map C
  let φ := evalRingHom v
  have h : (evalRingHom v).comp C = RingHom.id R := by
    ext a
    simp
  have ha : a.map φ = f.derivative := by
    change (f.derivative.map C).map (evalRingHom v) = _
    rw [map_map,h,map_id]
  have hb : b.map φ = C v - f := by
    change (C (X : R[X]) - f.map C).map (evalRingHom v) = _
    simp only [Polynomial.map_sub,Polynomial.map_C,map_map,h,map_id,coe_evalRingHom,eval_X]
  unfold criticalValueResultant
  calc
    (resultant a b 3 4).eval v = resultant (a.map φ) (b.map φ) 3 4 := by
      simpa only [φ, coe_evalRingHom] using (resultant_map_map a b 3 4 φ).symm
    _ = _ := congrArg₂ (fun u w : R[X] => resultant u w 3 4) ha hb

theorem resultant_eq_zero_of_eval_eq_zero
    {f g : R[X]} {m n : ℕ} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (h : m ≠ 0 ∨ n ≠ 0) {u : R} (hfu : f.eval u = 0) (hgu : g.eval u = 0) :
    resultant f g m n = 0 := by
  obtain ⟨a, b, _, _, hh⟩ := exists_mul_add_mul_eq_C_resultant f g hf hg h
  simpa [hfu, hgu] using (congrArg (fun p : R[X] => p.eval u) hh).symm

theorem criticalValueResultant_eval_eq_zero_of_derivative
    {f : R[X]} (hf : f.natDegree ≤ 4) {u : R} (hu : f.derivative.eval u = 0) :
    (criticalValueResultant f).eval (f.eval u) = 0 := by
  rw [criticalValueResultant_eval]
  apply resultant_eq_zero_of_eval_eq_zero
  · exact (natDegree_derivative_le _).trans (Nat.sub_le_sub_right hf 1)
  · exact (natDegree_sub_le _ _).trans (by simp [hf])
  · norm_num
  · exact hu
  · simp

end Resultant

section Roots

variable {K : Type*} [Field K]

theorem derivative_natDegree_of_quartic {f : K[X]} (hf : f.natDegree = 4) (h4 : (4 : K) ≠ 0) :
    f.derivative.natDegree = 3 := by
  refine le_antisymm (by simpa [hf] using natDegree_derivative_le f)
    (le_natDegree_of_ne_zero ?_)
  have h : f.coeff 4 ≠ 0 := by
    rw [← hf, coeff_natDegree]
    intro h
    have hf0 : f = 0 := leadingCoeff_eq_zero.mp h
    simp [hf0] at hf
  rw [coeff_derivative]
  convert mul_ne_zero h h4 using 1
  norm_num

theorem criticalValueResultant_eq_prod
    {f : K[X]} (hf : f.natDegree ≤ 4) (hd : f.derivative.natDegree = 3)
    (hs : f.derivative.Splits) :
    criticalValueResultant f =
      C (f.derivative.leadingCoeff ^ 4) *
        (f.derivative.roots.map fun a => X - C (f.eval a)).prod := by
  have hdeg : (f.derivative.map (C : K →+* K[X])).natDegree = 3 := by
    rw [natDegree_map_eq_of_injective C_injective, hd]
  have hbound : (C (X : K[X]) - f.map C).natDegree ≤ 4 := by
    exact (natDegree_sub_le _ _).trans (by simp [natDegree_map_eq_of_injective C_injective, hf])
  unfold criticalValueResultant
  rw [← hdeg, resultant_eq_prod_eval _ _ _ hbound (hs.map C),
    leadingCoeff_map_of_injective C_injective, hs.roots_map_of_injective C_injective, map_pow,
    Multiset.map_map]
  simp

theorem criticalValueResultant_natDegree
    {f : K[X]} (hf : f.natDegree ≤ 4) (hd : f.derivative.natDegree = 3) :
    (criticalValueResultant f).natDegree = 3 := by
  let i : K →+* AlgebraicClosure K := algebraMap K _
  have hfm : (f.map i).natDegree ≤ 4 := natDegree_map_le.trans hf
  have hdm : (f.map i).derivative.natDegree = 3 := by
    rwa [derivative_map, natDegree_map_eq_of_injective i.injective]
  have hs := IsAlgClosed.splits (f.map i).derivative
  have hn : (f.map i).derivative.leadingCoeff ≠ 0 := by
    intro h
    simp [leadingCoeff_eq_zero.mp h] at hdm
  rw [← natDegree_map_eq_of_injective i.injective (p := criticalValueResultant f),
    criticalValueResultant_map, criticalValueResultant_eq_prod hfm hdm hs,
    natDegree_C_mul (pow_ne_zero _ hn)]
  simpa only [Multiset.map_map, Function.comp_apply, Multiset.card_map,
    ← hs.natDegree_eq_card_roots, hdm] using
      natDegree_multiset_prod_X_sub_C_eq_card ((f.map i).derivative.roots.map (f.map i).eval)

theorem criticalValueResultant_eval_eq_zero_iff
    {f : K[X]} (hf : f.natDegree ≤ 4) (hd : f.derivative.natDegree = 3)
    (hs : f.derivative.Splits) (v : K) :
    (criticalValueResultant f).eval v = 0 ↔
      ∃ u : K, f.derivative.eval u = 0 ∧ f.eval u = v := by
  have hn : f.derivative ≠ 0 := by
    intro h
    simp [h] at hd
  rw [criticalValueResultant_eq_prod hf hd hs, eval_mul, eval_C, eval_multiset_prod,
    mul_eq_zero, or_iff_right (pow_ne_zero _ (mt leadingCoeff_eq_zero.mp hn)), Multiset.prod_eq_zero_iff,
    Multiset.map_map, Multiset.mem_map]
  simp only [Function.comp_apply, eval_sub, eval_X, eval_C, sub_eq_zero, mem_roots hn, IsRoot]
  exact exists_congr (fun u => and_congr_right' eq_comm)

end Roots

attribute [irreducible] criticalValueResultant

section Specialization

variable {R K F : Type*} [CommRing R] [Field K] [Field F]

/-- The substitution `T ↦ -δ - T` used when adding two critical values. -/
def reflectValue (δ : R) : R[X] := C (-δ) - X

@[simp] theorem reflectValue_map (i : R →+* K) (δ : R) :
    (reflectValue δ).map i = reflectValue (i δ) := by
  simp [reflectValue]

@[simp] theorem reflectValue_eval (δ v : R) :
    (reflectValue δ).eval v = -δ - v := by
  simp [reflectValue]

@[simp] theorem reflectValue_natDegree [Nontrivial R] (δ : R) :
    (reflectValue δ).natDegree = 1 := by
  rw [reflectValue, ← neg_sub, natDegree_neg, natDegree_X_sub_C]

theorem no_common_root_of_coprime_specialization
    (i : R →+* K) (hi : Function.Injective i) (ρ : R →+* F)
    {p q : R[X]} {m n : ℕ}
    (hm : (p.map ρ).natDegree = m) (hn : (q.map ρ).natDegree = n)
    (hmK : (p.map i).natDegree ≤ m) (hnK : (q.map i).natDegree ≤ n)
    (hsize : m ≠ 0 ∨ n ≠ 0) (hc : IsCoprime (p.map ρ) (q.map ρ))
    (u : K) (hp : (p.map i).eval u = 0) : (q.map i).eval u ≠ 0 := by
  intro hq
  have hK := resultant_eq_zero_of_eval_eq_zero hmK hnK hsize hp hq
  rw [resultant_map_map] at hK
  have hR := hi (hK.trans (map_zero i).symm)
  have hF : resultant (p.map ρ) (q.map ρ) m n = 0 := by
    rw [resultant_map_map, hR, map_zero]
  rw [← hm, ← hn] at hF
  exact resultant_ne_zero _ _ hc hF

theorem no_edge_critical_zero_of_resultant_specialization
    (i : R →+* K) (hi : Function.Injective i) (ρ : R →+* F)
    {f : R[X]} {δ : R}
    (hdeg : (f.map i).natDegree ≤ 4)
    (hF : (criticalValueResultant (f.map ρ)).eval (-ρ δ) ≠ 0)
    {u : K} (hu : (f.map i).derivative.eval u = 0) :
    i δ + (f.map i).eval u ≠ 0 := by
  intro h
  have hv : (f.map i).eval u = i (-δ) := by
    rw [map_neg]
    linear_combination h
  have hc := criticalValueResultant_eval_eq_zero_of_derivative hdeg hu
  rw [hv, ← criticalValueResultant_map, eval_map_apply] at hc
  have hz := hi (hc.trans (map_zero i).symm)
  exact hF (by simp only [← map_neg, ← criticalValueResultant_map, eval_map_apply, hz, map_zero])

theorem reflectedCriticalValueResultant_map (i : R →+* K) (g : R[X]) (δ : R) :
    ((criticalValueResultant g).comp (reflectValue δ)).map i =
      (criticalValueResultant (g.map i)).comp (reflectValue (i δ)) := by
  rw [Polynomial.map_comp, criticalValueResultant_map, reflectValue_map]

theorem reflectedCriticalValueResultant_natDegree {g : K[X]} (hg : g.natDegree ≤ 4)
    (hdg : g.derivative.natDegree = 3) (δ : K) :
    ((criticalValueResultant g).comp (reflectValue δ)).natDegree = 3 := by
  rw [natDegree_comp, reflectValue_natDegree, mul_one, criticalValueResultant_natDegree hg hdg]

theorem no_common_critical_value_of_resultant_specialization
    (i : R →+* K) (hi : Function.Injective i) (ρ : R →+* F)
    {f g : R[X]} {δ : R}
    (hfK : (f.map i).natDegree ≤ 4) (hgK : (g.map i).natDegree ≤ 4)
    (hdfK : (f.map i).derivative.natDegree = 3) (hdgK : (g.map i).derivative.natDegree = 3)
    (hfF : (f.map ρ).natDegree ≤ 4) (hgF : (g.map ρ).natDegree ≤ 4)
    (hdfF : (f.map ρ).derivative.natDegree = 3) (hdgF : (g.map ρ).derivative.natDegree = 3)
    (hF : IsCoprime (criticalValueResultant (f.map ρ))
      ((criticalValueResultant (g.map ρ)).comp (reflectValue (ρ δ))))
    (c : K) (hc : (criticalValueResultant (f.map i)).eval c = 0) :
      (criticalValueResultant (g.map i)).eval (-i δ - c) ≠ 0 := by
  have H := no_common_root_of_coprime_specialization i hi ρ
    (p := criticalValueResultant f) (q := (criticalValueResultant g).comp (reflectValue δ))
    (m := 3) (n := 3)
  simp only [criticalValueResultant_map, reflectedCriticalValueResultant_map,
    eval_comp, reflectValue_eval] at H
  exact H (criticalValueResultant_natDegree hfF hdfF)
    (reflectedCriticalValueResultant_natDegree hgF hdgF _)
    (criticalValueResultant_natDegree hfK hdfK).le
    (reflectedCriticalValueResultant_natDegree hgK hdgK _).le (by decide) hF c hc

theorem no_triangle_critical_zero_of_resultant_specialization
    (i : R →+* K) (hi : Function.Injective i) (ρ : R →+* F)
    {f g : R[X]} {δ : R}
    (hfK : (f.map i).natDegree ≤ 4) (hgK : (g.map i).natDegree ≤ 4)
    (hdfK : (f.map i).derivative.natDegree = 3) (hdgK : (g.map i).derivative.natDegree = 3)
    (hfF : (f.map ρ).natDegree ≤ 4) (hgF : (g.map ρ).natDegree ≤ 4)
    (hdfF : (f.map ρ).derivative.natDegree = 3) (hdgF : (g.map ρ).derivative.natDegree = 3)
    (hF : IsCoprime (criticalValueResultant (f.map ρ))
      ((criticalValueResultant (g.map ρ)).comp (reflectValue (ρ δ))))
    {u v : K} (hu : (f.map i).derivative.eval u = 0) (hv : (g.map i).derivative.eval v = 0) :
    i δ + (f.map i).eval u + (g.map i).eval v ≠ 0 := by
  intro hz
  have hsum : -i δ - (f.map i).eval u = (g.map i).eval v := by
    linear_combination -hz
  have hcu := criticalValueResultant_eval_eq_zero_of_derivative hfK hu
  have hcv := criticalValueResultant_eval_eq_zero_of_derivative hgK hv
  rw [← hsum] at hcv
  exact no_common_critical_value_of_resultant_specialization i hi ρ hfK hgK hdfK hdgK
    hfF hgF hdfF hdgF hF _ hcu hcv

end Specialization

end

end Mumford.Cubic
