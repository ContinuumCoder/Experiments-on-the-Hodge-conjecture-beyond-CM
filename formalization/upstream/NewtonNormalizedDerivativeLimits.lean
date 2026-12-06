import MumfordUpstream.NewtonNormalizedRows
import MumfordUpstream.NewtonFaceEulerCancellation

/-! Evaluations of polynomial coefficient rows on enlarged supports. -/

namespace Mumford.Cubic

open MvPolynomial Filter
open scoped Topology

noncomputable section
set_option maxHeartbeats 2200000

variable {ι : Type*} [Fintype ι]

private theorem eval_monomialValue (x : ι → ℂ) (a : ι →₀ ℕ) (c : ℂ) :
    eval x (monomial a c) = c * monomialValue x a := by
  rw [eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

/-- Evaluate on any specified finite support containing the polynomial. -/
theorem eval_sum_monomialValue (S f : MvPolynomial ι ℂ) (h : f.support ⊆ S.support)
    (x : ι → ℂ) : eval x f = ∑ a ∈ S.support, f.coeff a * monomialValue x a := by
  have he := congrArg (eval x) f.as_sum
  simp only [map_sum,eval_monomialValue] at he
  rw [he]
  apply Finset.sum_subset h
  intro a _ ha
  have hz : f.coeff a = 0 := by
    by_contra hn
    exact ha (mem_support_iff.mpr hn)
  simp [hz]

/-- Evaluate a logarithmic derivative on the enlarged support. -/
theorem logPartial_sum_monomialValue (S f : MvPolynomial ι ℂ) (h : f.support ⊆ S.support)
    (x : ι → ℂ) (i : ι) :
    x i * eval x (pderiv i f) = ∑ a ∈ S.support, (a i : ℂ) * f.coeff a * monomialValue x a := by
  classical
  have he := congrArg (fun g : MvPolynomial ι ℂ => eval x (X i * pderiv i g)) f.as_sum
  have hf : x i * eval x (pderiv i f) =
      ∑ a ∈ f.support, (a i : ℂ) * f.coeff a * monomialValue x a := by
    simpa only [map_mul,eval_X,map_sum,Finset.mul_sum,X_mul_pderiv_monomial,eval_monomialValue,
      map_nsmul,nsmul_eq_mul,map_natCast,mul_assoc] using he
  rw [hf]
  apply Finset.sum_subset h
  intro a _ ha
  have hz : f.coeff a = 0 := by
    by_contra hn
    exact ha (mem_support_iff.mpr hn)
  simp [hz]

/-- For bounded normalized derivative norms, the limiting Newton face
lies on the hypersurface. Its radial logarithmic derivative cancels,
and one partial derivative has a nonzero normalized limit. -/
theorem exists_newton_radial_cancellation [Nonempty ι]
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
    (htorus : ∀ n i, x n i ≠ 0) (hS : ∀ n, 0 < monomialScale S (x n))
    (hZero : Tendsto (fun n => eval (x n) (f n) / (monomialScale S (x n) : ℂ)) atTop (𝓝 0))
    (G : ℕ → ℝ) (B : ℝ)
    (hDeriv : ∀ n i, ‖eval (x n) (pderiv i (f n))‖ ≤ G n)
    (hBound : ∀ᶠ n in atTop, G n * ‖x n‖ ≤ B * monomialScale S (x n)) :
    ∃ (φ : ℕ → ℕ) (i : ι) (q : ℂ), StrictMono φ ∧ q ≠ 0 ∧
      Tendsto (fun n =>
        (∑ j, x (φ n) j * eval (x (φ n)) (pderiv j (f (φ n)))) / (monomialScale S (x (φ n)) : ℂ)) atTop (𝓝 0) ∧
      Tendsto (fun n =>
        x (φ n) i * eval (x (φ n)) (pderiv i (f (φ n))) / (monomialScale S (x (φ n)) : ℂ)) atTop (𝓝 q) := by
  classical
  obtain ⟨φ,v,u,a₀,i₀,w,y,hφ,hv,hu,ha₀,hi₀,hw,hy,hout,hin,hwout,hwin⟩ :=
    exists_joint_newton_face_coordinate_limit S x hx htorus hS
  let m := Finsupp.weight w a₀.val
  let P := weightedHomogeneousComponent w m f₀
  let c := v a₀ / monomialValue y a₀
  have hc : c ≠ 0 := div_ne_zero ha₀ (monomialValue_ne_zero hy _)
  have hRow (e : (ι →₀ ℕ) → ℂ) := tendsto_normalizedNewtonRow S f₀ hSub f hCoeff x φ hφ v a₀ w y hv ha₀ hy hout hin e
  have hV : Tendsto (fun n => eval (x (φ n)) (f (φ n)) / (monomialScale S (x (φ n)) : ℂ))
      atTop (𝓝 (c * eval y P)) := by
    simp only [eval_sum_monomialValue S _ (hSupp _),eval_sum_monomialValue P P (fun _ h => h)]
    simpa only [one_mul] using hRow (fun _ => 1)
  have hP₀ : eval y P = 0 :=
    (mul_eq_zero.mp (tendsto_nhds_unique hV (hZero.comp hφ.tendsto_atTop))).resolve_left hc
  let A (n : ℕ) (i : ι) :=
    x (φ n) i * eval (x (φ n)) (pderiv i (f (φ n))) / (monomialScale S (x (φ n)) : ℂ)
  let L (i : ι) := c * (y i * eval y (pderiv i P))
  have hL (i : ι) : Tendsto (fun n => A n i) atTop (𝓝 (L i)) := by
    simp only [A,L,logPartial_sum_monomialValue S _ (hSupp _),
      logPartial_sum_monomialValue P P (fun _ h => h)]
    exact hRow (fun a => (a i : ℂ))
  have hVan (i : ι) (hi : w i ≠ w i₀) : L i = 0 := by
    have hui : u i = 0 := by
      by_contra h
      exact hi (hwin i h)
    have hzero : Tendsto (fun n => ‖A n i‖) atTop (𝓝 0) := by
      have hu' := (hu i).norm.const_mul B
      rw [hui,norm_zero,mul_zero] at hu'
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hu'
      filter_upwards [hφ.tendsto_atTop.eventually hBound] with n hB
      have hN : 0 < ‖x (φ n)‖ := norm_pos_iff.mpr (fun h => htorus (φ n) i (congrFun h i))
      simp only [A,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (hS _).le,abs_of_nonneg hN.le]
      have h' : ‖x (φ n) i‖ * ‖eval (x (φ n)) (pderiv i (f (φ n)))‖ ≤
          (‖x (φ n) i‖ / ‖x (φ n)‖) * (B * monomialScale S (x (φ n))) := by
        calc
          _ ≤ ‖x (φ n) i‖ * G (φ n) := mul_le_mul_of_nonneg_left (hDeriv _ _) (norm_nonneg _)
          _ = (‖x (φ n) i‖ / ‖x (φ n)‖) * (G (φ n) * ‖x (φ n)‖) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hB (div_nonneg (norm_nonneg _) hN.le)
      apply (div_le_iff₀ (hS _)).2
      simpa only [mul_assoc,mul_left_comm] using h'
    exact norm_eq_zero.mp (tendsto_nhds_unique (hL i).norm hzero)
  have hEuler := sum_weighted_logPartial_eq w m P
    (weightedHomogeneousComponent_isWeightedHomogeneous (w := w) m f₀) y
  have hTotal : (∑ i, (w i : ℂ) * L i) = 0 := by
    have hd : (∑ i, (w i : ℂ) * L i) = c * ∑ i, (w i : ℂ) * (y i * eval y (pderiv i P)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)
    rw [hd,hEuler,hP₀,mul_zero,mul_zero]
  have hRad := sum_logGradient_eq_zero_of_single_weight w (w i₀) (hw i₀).ne' L hVan hTotal
  have hRef (b : S.support) : m ≤ Finsupp.weight w b.val := by
    by_cases h : v b = 0
    · exact (hout b h).le
    · exact (hin b h).1.ge
  obtain ⟨a,ha,hA⟩ := hMin w hw
  have hm : Finsupp.weight w a = m := le_antisymm (hA a₀ a₀.property) (hRef ⟨a,hSub ha⟩)
  obtain ⟨i,hi⟩ := hND w hw a ha (fun b hb => hA b (hSub hb)) y hy
  rw [hm] at hi
  refine ⟨φ,i,L i,hφ,mul_ne_zero hc (mul_ne_zero (hy i) hi),?_,hL i⟩
  rw [← hRad]
  exact (tendsto_finsetSum _ (fun j _ => hL j)).congr fun n => (Finset.sum_div _ _ _).symm

#print axioms exists_newton_radial_cancellation

end
end Mumford.Cubic
