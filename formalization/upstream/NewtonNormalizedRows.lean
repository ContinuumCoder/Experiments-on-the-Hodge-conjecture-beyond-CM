import MumfordUpstream.NewtonNormalizedCoordinateFace

/-! Limits of coefficient rows normalized by the sum of monomial
norms. The limits use the polynomial's actual weighted initial form. -/

namespace Mumford.Cubic

open MvPolynomial Filter
open scoped Topology

noncomputable section
set_option maxHeartbeats 2300000

variable {ι : Type*} [Fintype ι]

/-- A row built from polynomial coefficients has a normalized limit on
the exposed face, even if some coefficients vanish at the limit. -/
theorem tendsto_normalizedNewtonRow
    (S f₀ : MvPolynomial ι ℂ) (hSub : f₀.support ⊆ S.support)
    (f : ℕ → MvPolynomial ι ℂ) (hCoeff : ∀ a, Tendsto (fun n => (f n).coeff a) atTop (𝓝 (f₀.coeff a)))
    (x : ℕ → ι → ℂ) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (v : S.support → ℂ) (ref : S.support) (w : ι → ℝ) (y : ι → ℂ)
    (hv : ∀ a : S.support, Tendsto (fun n => monomialValue (x (φ n)) a /
        (monomialScale S (x (φ n)) : ℂ)) atTop (𝓝 (v a)))
    (href : v ref ≠ 0) (hy : ∀ i, y i ≠ 0)
    (hout : ∀ a : S.support, v a = 0 → Finsupp.weight w ref.val < Finsupp.weight w a.val)
    (hin : ∀ a : S.support, v a ≠ 0 → Finsupp.weight w a.val = Finsupp.weight w ref.val ∧
      v a / v ref = monomialValue y a / monomialValue y ref)
    (e : (ι →₀ ℕ) → ℂ) :
    let P := weightedHomogeneousComponent w (Finsupp.weight w ref.val) f₀
    Tendsto (fun n => (∑ a ∈ S.support, e a * (f (φ n)).coeff a * monomialValue (x (φ n)) a) /
        (monomialScale S (x (φ n)) : ℂ)) atTop
      (𝓝 ((v ref / monomialValue y ref) * (∑ a ∈ P.support, e a * P.coeff a * monomialValue y a))) := by
  classical
  intro P
  let m := Finsupp.weight w ref.val
  let c := v ref / monomialValue y ref
  let term (a : ι →₀ ℕ) := e a * f₀.coeff a *
    (if Finsupp.weight w a = m then monomialValue y a else 0)
  have hlim : Tendsto (fun n => (∑ a ∈ S.support, e a * (f (φ n)).coeff a * monomialValue (x (φ n)) a) /
      (monomialScale S (x (φ n)) : ℂ)) atTop
      (𝓝 (∑ a : S.support, e a * f₀.coeff a * v a)) := by
    refine (tendsto_finsetSum _ (fun (a : S.support) _ =>
      (tendsto_const_nhds.mul ((hCoeff a).comp hφ.tendsto_atTop)).mul (hv a))).congr ?_
    intro n
    simp only [Function.comp_apply, Finset.univ_eq_attach, ← mul_div_assoc, ← Finset.sum_div]
    rw [Finset.sum_attach S.support (fun a => e a * (f (φ n)).coeff a * monomialValue (x (φ n)) a)]
  have hsum : ∑ a ∈ P.support, e a * P.coeff a * monomialValue y a =
      ∑ a ∈ S.support, term a := by
    change (∑ a ∈ (weightedHomogeneousComponent w m f₀).support,
      e a * (weightedHomogeneousComponent w m f₀).coeff a * monomialValue y a) = _
    rw [support_weightedHomogeneousComponent,Finset.sum_filter]
    calc
      _ = ∑ a ∈ f₀.support, term a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : Finsupp.weight w a = m <;> simp [coeff_weightedHomogeneousComponent,term,ha]
      _ = _ := by
        apply Finset.sum_subset hSub
        intro a _ ha
        have hz : f₀.coeff a = 0 := by
          by_contra h
          exact ha (mem_support_iff.mpr h)
        simp [term,hz]
  have ht : (∑ a : S.support, e a * f₀.coeff a * v a) = c * (∑ a ∈ S.support, term a) := by
    rw [Finset.mul_sum,← Finset.sum_attach (s := S.support),← Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : v a = 0
    · have hh : Finsupp.weight w a.val ≠ m := (hout a h).ne'
      simp [term,h,hh]
    · obtain ⟨hm,hr⟩ := hin a h
      simp only [term,show Finsupp.weight w a.val = m from hm,ite_true]
      have he : v a = c * monomialValue y a := by
        have h₀ := monomialValue_ne_zero hy ref.val
        have hh := (div_eq_div_iff href h₀).mp hr
        dsimp [c]
        calc
          v a = (monomialValue y a * v ref) / monomialValue y ref :=
            (eq_div_iff h₀).mpr hh
          _ = _ := by ring
      rw [he]
      ring
  rw [hsum]
  exact ht ▸ hlim

#print axioms tendsto_normalizedNewtonRow

end
end Mumford.Cubic
