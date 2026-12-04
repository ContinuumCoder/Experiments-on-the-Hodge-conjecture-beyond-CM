import Mumford.CubicBranchConfiguration
import Mumford.CubicIncidencePencil
import Mumford.PolynomialPencilCriticalValues

/-! The base locus of the actual quartic pencil of an arbitrary ordered
eight-point configuration is smooth in every member with two nonzero coefficients. -/

namespace Mumford.CubicPlaneConfiguration

open MvPolynomial Mumford.Cubic TrivSqZeroExt

noncomputable section

variable {K : Type*} [Field K]

def branchLinear (p : IncidenceIndex → K) : IncidenceIndex → (Fin 4 → K) → K
  | .inl i, x => x i
  | .inr i, x => ∑ j, (branchPlaneRows p).entries i j * x j

def branchLinearPolynomial (p : IncidenceIndex → K) : IncidenceIndex → MvPolynomial (Fin 4) K
  | .inl i => X i
  | .inr i => ∑ j, C ((branchPlaneRows p).entries i j) * X j

theorem eval_branchLinearPolynomial (p : IncidenceIndex → K) (i : IncidenceIndex) (x : Fin 4 → K) :
    eval x (branchLinearPolynomial p i) = branchLinear p i x := by
  cases i <;> simp [branchLinearPolynomial, branchLinear, map_sum]

private theorem eval_branchLinearPolynomial_dual (p : IncidenceIndex → K) (i : IncidenceIndex) (x v : Fin 4 → K) :
    eval₂ (inlHom K K) (fun j => dualLift (x j) (v j)) (branchLinearPolynomial p i) =
      dualLift (branchLinear p i x) (branchLinear p i v) := by
  cases i
  · simp [branchLinear,branchLinearPolynomial]
  · apply TrivSqZeroExt.ext
    · change (fstHom K K K) _ = _
      simp [branchLinear,branchLinearPolynomial, map_sum, fst_dualLift]
    · change (sndHom K K) _ = _
      rw [snd_dualLift]
      simp [branchLinear,branchLinearPolynomial, map_sum, snd_mul, snd_dualLift, smul_eq_mul]

private abbrev interpolate (p : IncidenceIndex → K) (x : Fin 4 → K) :=
  Lagrange.interpolate Finset.univ (p ∘ Sum.inl) x

private theorem interpolate_eval (p : IncidenceIndex → K) (hp : Function.Injective p)
    (x : Fin 4 → K) (j : IncidenceIndex) : (interpolate p x).eval (p j) = branchLinear p j x := by
  rcases j with j | j
  · exact branchInterpolation_at_first_points p hp x j
  · exact branchPlaneRows_interpolation p x j

private def branchIncidentPlanes (p : IncidenceIndex → K) (x : Fin 4 → K) : Finset IncidenceIndex := by
  classical
  exact Finset.univ.filter (fun j => branchLinear p j x = 0)

private theorem branchLinear_at_most_three (p : IncidenceIndex → K) (hp : Function.Injective p)
    (x : Fin 4 → K) (hx : x ≠ 0) :
    (branchIncidentPlanes p x).card ≤ 3 := by
  classical
  let f := interpolate p x
  have hf : f ≠ 0 := by
    intro hzero
    apply hx
    funext i
    change x i = 0
    have hi := interpolate_eval p hp x (.inl i)
    change f.eval (p (.inl i)) = x i at hi
    simpa only [hzero,Polynomial.eval_zero] using hi.symm
  let s := branchIncidentPlanes p x
  have hd : f.natDegree ≤ 3 := Polynomial.natDegree_le_of_degree_le (by
    simpa [f] using Lagrange.degree_interpolate_le x (s := Finset.univ) (hp.comp Sum.inl_injective).injOn)
  calc
    s.card = (s.image p).card := (Finset.card_image_of_injective s hp).symm
    _ ≤ f.roots.toFinset.card := by
      apply Finset.card_le_card
      intro a ha
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hf]
      exact (interpolate_eval p hp x j).trans (Finset.mem_filter.mp (show j ∈ Finset.univ.filter _ from hj)).2
    _ ≤ f.roots.card := Multiset.toFinset_card_le _
    _ ≤ f.natDegree := Polynomial.card_roots' _
    _ ≤ 3 := hd

private theorem branchLinear_direction (p : IncidenceIndex → K) (hp : Function.Injective p)
    (i j : IncidenceIndex) (hij : i ≠ j) :
    ∃ v : Fin 4 → K, branchLinear p i v = 1 ∧ branchLinear p j v = 0 := by
  let a := p i
  let b := p j
  have hab : a - b ≠ 0 := sub_ne_zero.mpr (fun h => hij (hp h))
  let f := Polynomial.C (a-b)⁻¹ * (Polynomial.X - Polynomial.C b)
  let v : Fin 4 → K := fun k => f.eval (p (.inl k))
  have hd : f.natDegree ≤ 1 := (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_sub_C_le b)
  have hi : interpolate p v = f := by
    symm
    apply Lagrange.eq_interpolate (hp.comp Sum.inl_injective).injOn
    simpa using (Polynomial.degree_le_of_natDegree_le hd).trans_lt (by norm_num : (1 : WithBot ℕ) < 4)
  refine ⟨v,?_,?_⟩
  · rw [← interpolate_eval p hp,hi]
    simp [f,a,b,inv_mul_cancel₀ hab]
  · rw [← interpolate_eval p hp,hi]
    simp [f,b]

def branchQuartic (p : IncidenceIndex → K) (block : Fin 4 → IncidenceIndex) : MvPolynomial (Fin 4) K :=
  ∏ i, branchLinearPolynomial p (block i)

def branchQuarticPencil (p : IncidenceIndex → K) (a b : K) : MvPolynomial (Fin 4) K :=
  C a * branchQuartic p Sum.inl + C b * branchQuartic p Sum.inr

private theorem one_block_unique_zero (p : IncidenceIndex → K) (hp : Function.Injective p)
    (x : Fin 4 → K) (hx : x ≠ 0)
    (h₀ : eval x (branchQuartic p Sum.inl) = 0) (h₁ : eval x (branchQuartic p Sum.inr) = 0) :
    (∃ i j : Fin 4, branchLinear p (.inl i) x = 0 ∧ branchLinear p (.inr j) x = 0 ∧
      ∀ k, k ≠ i → branchLinear p (.inl k) x ≠ 0) ∨
    (∃ i j : Fin 4, branchLinear p (.inl i) x = 0 ∧ branchLinear p (.inr j) x = 0 ∧
      ∀ k, k ≠ j → branchLinear p (.inr k) x ≠ 0) := by
  classical
  simp only [branchQuartic, map_prod, eval_branchLinearPolynomial] at h₀ h₁
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp h₀
  obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp h₁
  let s := Finset.univ.filter (fun k : Fin 4 => branchLinear p (.inl k) x = 0)
  let t := Finset.univ.filter (fun k : Fin 4 => branchLinear p (.inr k) x = 0)
  have hs : i ∈ s := by simp [s,hi]
  have ht : j ∈ t := by simp [t,hj]
  have he : s.disjSum t = branchIncidentPlanes p x := by
    ext k
    cases k <;> simp [branchIncidentPlanes,s,t,Finset.mem_disjSum]
  have hc := branchLinear_at_most_three p hp x hx
  rw [← he,Finset.card_disjSum] at hc
  have hs₀ := Finset.card_pos.mpr ⟨i,hs⟩
  have ht₀ := Finset.card_pos.mpr ⟨j,ht⟩
  by_cases h : s.card = 1
  · have hi' : s = {i} := (Finset.card_eq_one.mp h).elim fun l hl => by
      rwa [show l = i from (Finset.mem_singleton.mp (hl ▸ hs)).symm] at hl
    exact Or.inl ⟨i,j,hi,hj,fun k hk hz => hk (Finset.mem_singleton.mp (hi' ▸ (show k ∈ s from by simp [s,hz])))⟩
  · have h' : t.card = 1 := by omega
    have hj' : t = {j} := (Finset.card_eq_one.mp h').elim fun l hl => by
      rwa [show l = j from (Finset.mem_singleton.mp (hl ▸ ht)).symm] at hl
    exact Or.inr ⟨i,j,hi,hj,fun k hk hz => hk (Finset.mem_singleton.mp (hj' ▸ (show k ∈ t from by simp [t,hz])))⟩

/-- The actual quartic polynomial has a nonzero tangent derivative at any
nonzero homogeneous base point, for every pencil member with two nonzero coefficients. -/
theorem branchQuarticPencil_basePoint_smooth (p : IncidenceIndex → K) (hp : Function.Injective p)
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (x : Fin 4 → K) (hx : x ≠ 0)
    (h₀ : eval x (branchQuartic p Sum.inl) = 0) (h₁ : eval x (branchQuartic p Sum.inr) = 0) :
    ∃ v : Fin 4 → K,
      (eval₂ (inlHom K K) (fun j => dualLift (x j) (v j)) (branchQuarticPencil p a b)).snd ≠ 0 := by
  rcases one_block_unique_zero p hp x hx h₀ h₁ with ⟨i,j,hi,hj,hrest⟩ | ⟨i,j,hi,hj,hrest⟩
  · obtain ⟨v,hv,hv'⟩ := branchLinear_direction p hp (.inl i) (.inr j) (by simp)
    refine ⟨v,?_⟩
    have hL := product_lifts_snd_ne_zero_of_one (fun k => branchLinear p (.inl k) x)
      (fun k => branchLinear p (.inl k) v) i hi hv hrest
    have hR := product_lifts_eq_zero (fun k => branchLinear p (.inr k) x)
      (fun k => branchLinear p (.inr k) v) j hj hv'
    simp only [branchQuarticPencil,branchQuartic,eval₂_add,eval₂_mul,eval₂_C,eval₂_prod,eval_branchLinearPolynomial_dual]
    rw [hR,mul_zero,add_zero]
    simpa [snd_mul,smul_eq_mul,ha] using mul_ne_zero ha hL
  · obtain ⟨v,hv,hv'⟩ := branchLinear_direction p hp (.inr j) (.inl i) (by simp)
    refine ⟨v,?_⟩
    have hR := product_lifts_snd_ne_zero_of_one (fun k => branchLinear p (.inr k) x)
      (fun k => branchLinear p (.inr k) v) j hj hv hrest
    have hL := product_lifts_eq_zero (fun k => branchLinear p (.inl k) x)
      (fun k => branchLinear p (.inl k) v) i hi hv'
    simp only [branchQuarticPencil,branchQuartic,eval₂_add,eval₂_mul,eval₂_C,eval₂_prod,eval_branchLinearPolynomial_dual]
    rw [hL,mul_zero,zero_add]
    simpa [snd_mul,smul_eq_mul,hb] using mul_ne_zero hb hR

#print axioms branchQuarticPencil_basePoint_smooth

/-- For any eight distinct complex branch points, the quartic pencil has
smooth projective members away from a finite subset of its affine parameter line. -/
theorem branchQuarticPencil_cofinite_smooth (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    ∃ bad : Set ℂ, bad.Finite ∧ ∀ c ∉ bad, ∀ x : Fin 4 → ℂ, x ≠ 0 →
      eval x (branchQuarticPencil p 1 c) = 0 →
        ¬ ∀ i, eval x (pderiv i (branchQuarticPencil p 1 c)) = 0 := by
  let P := branchQuartic p Sum.inl
  let Q := branchQuartic p Sum.inr
  let bad := {c : ℂ | ∃ y : Fin 4 → ℂ, eval y Q ≠ 0 ∧ eval y (P + C c * Q) = 0 ∧
    ∀ i, eval y (pderiv i (P + C c * Q)) = 0}
  refine ⟨{0} ∪ bad,(Set.finite_singleton 0).union (Mumford.PolynomialPencil.finite_criticalParameters P Q),?_⟩
  intro c hc x hx h₀ hD
  have hP : branchQuarticPencil p 1 c = P + C c * Q := by simp [branchQuarticPencil,P,Q]
  have hc₀ : c ≠ 0 := fun h => hc (Or.inl h)
  by_cases hQ : eval x Q = 0
  · have hZ : eval x P = 0 := by
      simpa only [hP,map_add,map_mul,hQ,mul_zero,add_zero] using h₀
    obtain ⟨v,hv⟩ := branchQuarticPencil_basePoint_smooth p hp one_ne_zero hc₀ x hx hZ hQ
    apply hv
    change (evalAtDual (branchQuarticPencil p 1 c) x v).snd = 0
    rw [evalAtDual_snd]
    simp [hD]
  · apply hc
    exact Or.inr ⟨x,hQ,hP ▸ h₀,fun i => hP ▸ hD i⟩

#print axioms branchQuarticPencil_cofinite_smooth

private theorem fixedPencilParameter_injective (k : ℂ) (hk : k ≠ 0) :
    Function.Injective (fun s : {s : ℂ // s ≠ 0} => (s.val - 1) / (k * s.val)) := by
  intro s t h
  have h₁ := (div_eq_div_iff (mul_ne_zero hk s.property) (mul_ne_zero hk t.property)).mp h
  have h₂ : k * ((s.val-1) * t.val) = k * ((t.val-1) * s.val) := by
    calc
      _ = (s.val-1) * (k * t.val) := by ring
      _ = (t.val-1) * (k * s.val) := h₁
      _ = _ := by ring
  have h₃ := mul_left_cancel₀ hk h₂
  apply Subtype.ext
  linear_combination h₃

/-- For each nonzero fixed parameter, the exact quartic in the original
fibration is smooth for all but finitely many `s`. This includes every
degree of the even cyclic cover construction. -/
theorem branchQuarticFixedCover_cofinite_smooth (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (m : ℕ) {c : ℂ} (hc : c ≠ 0) :
    ∃ bad : Set ℂ, bad.Finite ∧ ∀ s ∉ bad, s ≠ 0 ∧ s ≠ 1 ∧ ∀ x : Fin 4 → ℂ, x ≠ 0 →
      eval x (branchQuarticPencil p (c^m * s) (s - 1)) = 0 →
        ¬ ∀ i, eval x (pderiv i (branchQuarticPencil p (c^m * s) (s - 1))) = 0 := by
  obtain ⟨bad,hfin,h⟩ := branchQuarticPencil_cofinite_smooth p hp
  let k := c^m
  have hk : k ≠ 0 := pow_ne_zero m hc
  let f (s : {s : ℂ // s ≠ 0}) := (s.val - 1) / (k * s.val)
  let U := f ⁻¹' bad
  have hU : U.Finite := hfin.preimage (fixedPencilParameter_injective k hk).injOn
  refine ⟨{0,1} ∪ Subtype.val '' U, ((Set.finite_singleton 1).insert 0).union (hU.image _),?_⟩
  intro s hs
  have hs₀ : s ≠ 0 := fun h' => hs (Or.inl (by simp [h']))
  have hs₁ : s ≠ 1 := fun h' => hs (Or.inl (by simp [h']))
  let t := f ⟨s,hs₀⟩
  have hgood : t ∉ bad := fun h' => hs (Or.inr ⟨⟨s,hs₀⟩,h',rfl⟩)
  refine ⟨hs₀,hs₁,fun x hx hzero hD => ?_⟩
  have hks : k * s ≠ 0 := mul_ne_zero hk hs₀
  have ht : (k * s) * t = s - 1 := by
    change (k*s) * ((s-1)/(k*s)) = s-1
    field_simp
  have hscale : branchQuarticPencil p (c^m * s) (s-1) = C (k*s) * branchQuarticPencil p 1 t := by
    change branchQuarticPencil p (k*s) (s-1) = _
    simp only [branchQuarticPencil,map_one,one_mul,mul_add,← mul_assoc,← map_mul,ht]
  apply h _ hgood x hx
  · rw [hscale,map_mul,eval_C] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left hks
  · intro i
    have hd := hD i
    rw [hscale,pderiv_C_mul,map_mul,eval_C] at hd
    exact (mul_eq_zero.mp hd).resolve_left hks

#print axioms branchQuarticFixedCover_cofinite_smooth

end

end Mumford.CubicPlaneConfiguration
