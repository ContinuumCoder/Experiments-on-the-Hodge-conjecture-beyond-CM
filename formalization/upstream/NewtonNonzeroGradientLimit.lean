import MumfordUpstream.NewtonNormalizedDerivativeLimits

/-! Nondegeneracy on the limiting Newton faces gives a quantitative
obstruction to a vanishing normalized logarithmic gradient. -/

namespace Mumford.Cubic

open MvPolynomial Filter
open scoped Topology

noncomputable section
set_option maxHeartbeats 1800000

variable {ι : Type*} [Fintype ι]

theorem exists_nonzero_normalizedLogPartial_limit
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
    (htorus : ∀ n i, x n i ≠ 0) (hS : ∀ n, 0 < monomialScale S (x n)) :
    ∃ (φ : ℕ → ℕ) (i : ι) (q : ℂ), StrictMono φ ∧ q ≠ 0 ∧
      Tendsto (fun n =>
        x (φ n) i * eval (x (φ n)) (pderiv i (f (φ n))) / (monomialScale S (x (φ n)) : ℂ)) atTop (𝓝 q) := by
  classical
  obtain ⟨φ,v,a₀,w,y,hφ,hv,ha₀,hw,hy,hout,hin⟩ :=
    exists_normalized_monomial_face_limit S x hx htorus hS
  let m := Finsupp.weight w a₀.val
  let P := weightedHomogeneousComponent w m f₀
  let c := v a₀ / monomialValue y a₀
  have hOff (a : S.support) (h : v a = 0) : m < Finsupp.weight w a.val :=
    hout a (by rw [h,zero_div])
  have hOn (a : S.support) (h : v a ≠ 0) : Finsupp.weight w a.val = m ∧
      v a / v a₀ = monomialValue y a / monomialValue y a₀ :=
    hin a (div_ne_zero h ha₀)
  have hRef (b : S.support) : m ≤ Finsupp.weight w b.val := by
    by_cases hb : v b = 0
    · exact (hOff b hb).le
    · exact (hOn b hb).1.ge
  obtain ⟨a,ha,hA⟩ := hMin w hw
  have hm : Finsupp.weight w a = m := le_antisymm (hA a₀ a₀.property) (hRef ⟨a,hSub ha⟩)
  obtain ⟨i,hi⟩ := hND w hw a ha (fun b hb => hA b (hSub hb)) y hy
  rw [hm] at hi
  let q := c * (y i * eval y (pderiv i P))
  have hq : q ≠ 0 := mul_ne_zero (div_ne_zero ha₀ (monomialValue_ne_zero hy _)) (mul_ne_zero (hy i) hi)
  refine ⟨φ,i,q,hφ,hq,?_⟩
  simp only [q,logPartial_sum_monomialValue S _ (hSupp _),
    logPartial_sum_monomialValue P P (fun _ hh => hh)]
  exact tendsto_normalizedNewtonRow S f₀ hSub f hCoeff x φ hφ v a₀ w y hv ha₀ hy hOff hOn (fun a => (a i : ℂ))

#print axioms exists_nonzero_normalizedLogPartial_limit

end
end Mumford.Cubic
