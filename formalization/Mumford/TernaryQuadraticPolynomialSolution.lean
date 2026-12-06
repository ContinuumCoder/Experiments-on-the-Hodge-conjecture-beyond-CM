import Mumford.FewerEquationsThanVariables
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.Localization.Integer

/-! Tsen's coefficient argument for a homogeneous ternary quadratic form
over a polynomial ring in one variable. -/

namespace Mumford

open scoped Polynomial

noncomputable section

set_option maxHeartbeats 1200000

variable {k : Type*} [Field k]

private abbrev CoordinateRing (k : Type*) [Field k] (n : ℕ) :=
  MvPolynomial (Fin (3 * (n + 1))) k

private abbrev coordinateIndex {n : ℕ} (i : Fin 3) (j : Fin (n + 1)) :
    Fin (3 * (n + 1)) := finProdFinEquiv (i, j)

private def ternaryForm {R : Type*} [CommRing R] (a : Fin 3 → Fin 3 → R) (v : Fin 3 → R) : R :=
  ∑ i, ∑ j, a i j * v i * v j

private def coordinatePolynomial (k : Type*) [Field k] (n : ℕ) (i : Fin 3) :
    (CoordinateRing k n)[X] :=
  ∑ j : Fin (n + 1), Polynomial.monomial j.val (MvPolynomial.X (coordinateIndex i j))

private theorem coordinatePolynomial_natDegree (n : ℕ) (i : Fin 3) :
    (coordinatePolynomial k n i).natDegree ≤ n := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ j.isLt)

private theorem coordinatePolynomial_coeff (n : ℕ) (i : Fin 3) (j : Fin (n + 1)) :
    (coordinatePolynomial k n i).coeff j.val = MvPolynomial.X (coordinateIndex i j) := by
  rw [coordinatePolynomial, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
  · exact Polynomial.coeff_monomial_same _ _
  · intro b _ hb
    have h : b.val ≠ j.val := fun h => hb (Fin.ext h)
    simp [Polynomial.coeff_monomial, h]
  · exact fun h => (h (Finset.mem_univ j)).elim

private theorem coordinatePolynomial_map_zero (n : ℕ) (i : Fin 3) :
    (coordinatePolynomial k n i).map (MvPolynomial.eval 0) = 0 := by
  apply Polynomial.ext
  intro j
  rw [Polynomial.coeff_map, coordinatePolynomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_zero, map_sum]
  apply Finset.sum_eq_zero
  intro b _
  by_cases h : b.val = j <;> simp [Polynomial.coeff_monomial, h]

private theorem ternaryForm_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a : Fin 3 → Fin 3 → R) (v : Fin 3 → R) :
    f (ternaryForm a v) = ternaryForm (fun i j => f (a i j)) (fun i => f (v i)) := by
  simp [ternaryForm, map_sum]

/-- Every ternary quadratic form with polynomial coefficients over the
algebraically closed field has a nonzero polynomial zero. -/
theorem ternaryQuadratic_exists_polynomial_zero [IsAlgClosed k] (a : Fin 3 → Fin 3 → k[X]) :
    ∃ v : Fin 3 → k[X], v ≠ 0 ∧ ∑ i, ∑ j, a i j * v i * v j = 0 := by
  let n := (Finset.univ : Finset (Fin 3 × Fin 3)).sup fun ij => (a ij.1 ij.2).natDegree
  let A (i j : Fin 3) : (CoordinateRing k n)[X] := (a i j).map MvPolynomial.C
  let p := ternaryForm A (coordinatePolynomial k n)
  let f (i : Fin (3 * n + 1)) := p.coeff i.val
  have hA (i j : Fin 3) : (A i j).natDegree ≤ n :=
    Polynomial.natDegree_map_le.trans
      (Finset.le_sup (f := fun ij : Fin 3 × Fin 3 => (a ij.1 ij.2).natDegree) (Finset.mem_univ (i,j)))
  have hDegree : p.natDegree ≤ 3 * n := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    have h := (Polynomial.natDegree_mul_le :
      ((A i j * coordinatePolynomial k n i) * coordinatePolynomial k n j).natDegree ≤
        (A i j * coordinatePolynomial k n i).natDegree + (coordinatePolynomial k n j).natDegree)
    have h' := (Polynomial.natDegree_mul_le :
      (A i j * coordinatePolynomial k n i).natDegree ≤
        (A i j).natDegree + (coordinatePolynomial k n i).natDegree)
    have hi := coordinatePolynomial_natDegree (k := k) n i
    have hj := coordinatePolynomial_natDegree (k := k) n j
    have ha := hA i j
    omega
  have hZero (i : Fin (3 * n + 1)) : MvPolynomial.eval 0 (f i) = 0 := by
    have hz : p.map (MvPolynomial.eval 0) = 0 := by
      change Polynomial.mapRingHom (MvPolynomial.eval 0) (ternaryForm A (coordinatePolynomial k n)) = 0
      rw [ternaryForm_map]
      change (∑ b, ∑ c, (A b c).map (MvPolynomial.eval 0) *
        (coordinatePolynomial k n b).map (MvPolynomial.eval 0) *
        (coordinatePolynomial k n c).map (MvPolynomial.eval 0)) = 0
      simp only [coordinatePolynomial_map_zero, mul_zero, Finset.sum_const_zero]
    rw [show f i = p.coeff i.val from rfl, ← Polynomial.coeff_map, hz, Polynomial.coeff_zero]
  obtain ⟨w, hw, hW⟩ := exists_nonzero_zero_of_fewer_equations (by omega : 3*n + 1 < 3*(n+1)) f hZero
  let v (i : Fin 3) : k[X] := (coordinatePolynomial k n i).map (MvPolynomial.eval w)
  have hv : v ≠ 0 := by
    intro h
    apply hw
    funext j
    obtain ⟨⟨b,c⟩, rfl⟩ :=
      (finProdFinEquiv : Fin 3 × Fin (n + 1) ≃ Fin (3 * (n + 1))).surjective j
    have hC := congrArg (fun q : k[X] => q.coeff c.val) (congrFun h b)
    change ((coordinatePolynomial k n b).map (MvPolynomial.eval w)).coeff c.val = 0 at hC
    rw [Polynomial.coeff_map, coordinatePolynomial_coeff, MvPolynomial.eval_X] at hC
    exact hC
  refine ⟨v, hv, ?_⟩
  have hPoly : p.map (MvPolynomial.eval w) = 0 := by
    apply Polynomial.ext
    intro j
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hj : j < 3 * n + 1
    · exact hW ⟨j,hj⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j), map_zero]
  have hA' (i j : Fin 3) : ((a i j).map MvPolynomial.C).map (MvPolynomial.eval w) = a i j := by
    rw [Polynomial.map_map]
    have he : (MvPolynomial.eval w).comp MvPolynomial.C = RingHom.id k := by
      ext z
      change (MvPolynomial.eval w) (MvPolynomial.C z) = z
      exact MvPolynomial.eval_C z
    rw [he, Polynomial.map_id]
  change Polynomial.mapRingHom (MvPolynomial.eval w) (ternaryForm A (coordinatePolynomial k n)) = 0 at hPoly
  rw [ternaryForm_map] at hPoly
  change (∑ i, ∑ j, ((a i j).map MvPolynomial.C).map (MvPolynomial.eval w) * v i * v j) = 0 at hPoly
  simpa only [hA'] using hPoly

#print axioms ternaryQuadratic_exists_polynomial_zero

/-- Every conic over a rational function field over an algebraically
closed field has a rational point, expressed as a nonzero vector. -/
theorem ternaryQuadratic_exists_rationalFunction_zero [IsAlgClosed k]
    (a : Fin 3 → Fin 3 → RatFunc k) :
    ∃ v : Fin 3 → RatFunc k, v ≠ 0 ∧ ∑ i, ∑ j, a i j * v i * v j = 0 := by
  let f := algebraMap k[X] (RatFunc k)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors k[X])
    (fun ij : Fin 3 × Fin 3 => a ij.1 ij.2)
  choose b hb using hd
  obtain ⟨v, hv, hV⟩ := ternaryQuadratic_exists_polynomial_zero fun i j => b (i,j)
  let w : Fin 3 → RatFunc k := fun i => f (v i)
  have hw : w ≠ 0 := by
    intro h
    apply hv
    funext i
    apply RatFunc.algebraMap_injective
    exact (congrFun h i).trans (map_zero f).symm
  have hV' : ∑ i, ∑ j, f (b (i,j)) * w i * w j = 0 := by
    simpa only [map_sum, map_mul, map_zero, w] using congrArg f hV
  have hMul : f (d : k[X]) * (∑ i, ∑ j, a i j * w i * w j) =
      ∑ i, ∑ j, f (b (i,j)) * w i * w j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hij : f (b (i,j)) = f (d : k[X]) * a i j := by
      simpa only [f, Algebra.smul_def] using hb (i,j)
    rw [hij]
    ring
  exact ⟨w, hw, (mul_eq_zero.mp (hMul.trans hV')).resolve_left
    (RatFunc.algebraMap_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp d.property))⟩

#print axioms ternaryQuadratic_exists_rationalFunction_zero

/-- For the nonsingular double plane conic after projection from a
branch node, the rational point can be chosen in the affine chart. -/
theorem exists_affine_rationalFunction_conic_point [IsAlgClosed k] [CharZero k]
    (a b c : RatFunc k) (hΔ : b ^ 2 - 4 * a * c ≠ 0) :
    ∃ x y : RatFunc k, y ^ 2 = a * x^2 + b*x + c := by
  classical
  let A (i j : Fin 3) : RatFunc k :=
    if i = 0 then (if j = 0 then -a else if j = 2 then -b else 0)
    else if i = 1 ∧ j = 1 then 1 else if i = 2 ∧ j = 2 then -c else 0
  obtain ⟨v, hv, hV⟩ := ternaryQuadratic_exists_rationalFunction_zero A
  have hQ : v 1 ^ 2 = a * v 0 ^ 2 + b * v 0 * v 2 + c * v 2 ^ 2 := by
    simp [A, Fin.sum_univ_three] at hV
    linear_combination hV
  by_cases hz : v 2 = 0
  · have hQ' : v 1 ^ 2 = a * v 0 ^ 2 := by simpa [hz] using hQ
    have hx : v 0 ≠ 0 := by
      intro h
      have hy : v 1 = 0 := by
        by_contra hy
        exact pow_ne_zero 2 hy (by simpa [h] using hQ')
      apply hv
      funext i
      fin_cases i
      · exact h
      · exact hy
      · exact hz
    let α := v 1 / v 0
    have hα : α ^ 2 = a := by
      change (v 1 / v 0) ^ 2 = a
      rw [div_pow, hQ', mul_div_cancel_right₀ _ (pow_ne_zero 2 hx)]
    by_cases ha : α = 0
    · have hb : b ≠ 0 := by
        intro hb
        apply hΔ
        simp [← hα, ha, hb]
      refine ⟨-c / b, 0, ?_⟩
      rw [← hα, ha]
      field_simp
      ring
    · let t : RatFunc k := if b = 0 then 1 else 0
      have hd : 2 * α * t - b ≠ 0 := by
        by_cases hb : b = 0
        · simpa [t, hb] using mul_ne_zero (by norm_num : (2 : RatFunc k) ≠ 0) ha
        · simpa [t, hb] using hb
      let x := (c - t ^ 2) / (2 * α * t - b)
      have hX : x * (2 * α * t - b) = c - t ^ 2 := div_mul_cancel₀ _ hd
      refine ⟨x, α*x+t, ?_⟩
      rw [← hα]
      linear_combination hX
  · refine ⟨v 0 / v 2, v 1 / v 2, ?_⟩
    field_simp
    linear_combination hQ

#print axioms exists_affine_rationalFunction_conic_point

end
end Mumford
