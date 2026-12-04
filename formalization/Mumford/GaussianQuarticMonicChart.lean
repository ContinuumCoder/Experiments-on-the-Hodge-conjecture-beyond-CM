import Mumford.CubicBranchQuarticPencil

/-! The affine monic-cubic chart and the homogeneous evaluation
coordinates describe the same quartic pencil. -/

namespace Mumford.CubicPlaneConfiguration

open Mumford.Cubic Polynomial

noncomputable section

variable {K : Type*} [Field K]

def monicIncidenceCubic (a : Fin 3 → K) : K[X] :=
  X ^ 3 - C (a 0) * X ^ 2 + C (a 1) * X - C (a 2)

def monicIncidenceVector (p : IncidenceIndex → K) (a : Fin 3 → K) (j : Fin 4) : K :=
  (monicIncidenceCubic a).eval (p (.inl j))

theorem monicIncidenceCubic_degree_le (a : Fin 3 → K) : (monicIncidenceCubic a).degree ≤ 3 := by
  unfold monicIncidenceCubic
  have h₂ : (C (a 0) * X ^ 2 : K[X]).degree ≤ 3 := by
    apply degree_le_of_natDegree_le
    exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le 2).trans (by decide))
  have h₁ : (C (a 1) * X : K[X]).degree ≤ 3 := by
    apply degree_le_of_natDegree_le
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; decide)
  apply (degree_sub_le _ _).trans
  apply max_le
  · apply (degree_add_le _ _).trans
    apply max_le
    · apply (degree_sub_le _ _).trans
      rw [degree_X_pow]
      exact max_le le_rfl h₂
    · exact h₁
  · exact (degree_C_le).trans (by norm_num)

theorem monicIncidenceVector_interpolate (p : IncidenceIndex → K)
    (hp : Function.Injective p) (a : Fin 3 → K) :
    Lagrange.interpolate Finset.univ (p ∘ Sum.inl) (monicIncidenceVector p a) = monicIncidenceCubic a := by
  symm
  apply Lagrange.eq_interpolate (hp.comp Sum.inl_injective).injOn
  simpa using (monicIncidenceCubic_degree_le a).trans_lt (by norm_num : (3 : WithBot ℕ) < 4)

theorem branchLinear_monicIncidenceVector (p : IncidenceIndex → K)
    (hp : Function.Injective p) (a : Fin 3 → K) (j : IncidenceIndex) :
    branchLinear p j (monicIncidenceVector p a) = (monicIncidenceCubic a).eval (p j) := by
  cases j with
  | inl i => rfl
  | inr i =>
    change (∑ k, (branchPlaneRows p).entries i k * monicIncidenceVector p a k) = _
    rw [← branchPlaneRows_interpolation, monicIncidenceVector_interpolate p hp]

theorem branchQuarticPencil_monicIncidenceVector (p : IncidenceIndex → K)
    (hp : Function.Injective p) (a : Fin 3 → K) (u v : K) :
    MvPolynomial.eval (monicIncidenceVector p a) (branchQuarticPencil p u v) =
      u * (∏ j : Fin 4, (monicIncidenceCubic a).eval (p (.inl j))) +
      v * (∏ j : Fin 4, (monicIncidenceCubic a).eval (p (.inr j))) := by
  simp [branchQuarticPencil, branchQuartic, map_prod, eval_branchLinearPolynomial,
    branchLinear_monicIncidenceVector p hp]

private def cubicPolynomial (a : Fin 4 → K) : K[X] :=
  C (a 3) * X ^ 3 - C (a 0) * X ^ 2 + C (a 1) * X - C (a 2)

private theorem cubicPolynomial_degree_lt (a : Fin 4 → K) : (cubicPolynomial a).degree < 4 := by
  unfold cubicPolynomial
  have hg (u : K) (n : ℕ) (hn : n ≤ 3) : (C u * X ^ n : K[X]).degree ≤ 3 := by
    apply degree_le_of_natDegree_le
    exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le n).trans hn)
  have h₁ : (C (a 1) * X : K[X]).degree ≤ 3 := by simpa using hg (a 1) 1 (by decide)
  have h₀ : (C (a 2)).degree ≤ 3 := (degree_C_le).trans (by norm_num)
  have h₂ := (degree_sub_le (C (a 3) * X ^ 3) (C (a 0) * X ^ 2)).trans
    (max_le (hg _ _ (by decide)) (hg _ _ (by decide)))
  exact ((degree_sub_le _ _).trans (max_le ((degree_add_le _ _).trans (max_le h₂ h₁)) h₀)).trans_lt
    (by norm_num)

private def cubicIncidenceLinearMap (p : IncidenceIndex → K) : (Fin 4 → K) →ₗ[K] (Fin 4 → K) where
  toFun a j := (cubicPolynomial a).eval (p (.inl j))
  map_add' a b := by funext j; simp [cubicPolynomial]; ring
  map_smul' u a := by funext j; simp [cubicPolynomial]; ring

private theorem cubicIncidenceLinearMap_injective (p : IncidenceIndex → K) (hp : Function.Injective p) :
    Function.Injective (cubicIncidenceLinearMap p) := by
  intro a b hab
  have hPoly (x : Fin 4 → K) : cubicPolynomial x =
      Lagrange.interpolate Finset.univ (p ∘ Sum.inl) (cubicIncidenceLinearMap p x) := by
    apply Lagrange.eq_interpolate (hp.comp Sum.inl_injective).injOn
    simpa using cubicPolynomial_degree_lt x
  have h : cubicPolynomial a = cubicPolynomial b := (hPoly a).trans ((congrArg _ hab).trans (hPoly b).symm)
  have hc (j : ℕ) := congrArg (fun v : K[X] => v.coeff j) h
  ext i
  fin_cases i
  · have h' := hc 2; simpa [cubicPolynomial,coeff_C_mul,coeff_X_pow,coeff_X] using h'
  · have h' := hc 1; simpa [cubicPolynomial,coeff_C_mul,coeff_X_pow,coeff_X] using h'
  · have h' := hc 0; simpa [cubicPolynomial,coeff_C_mul,coeff_X_pow,coeff_X] using h'
  · have h' := hc 3; simpa [cubicPolynomial,coeff_C_mul,coeff_X_pow,coeff_X] using h'

/-- The homogeneous coordinate system given by evaluating a cubic at the
first four branch points is a linear change of coordinates. -/
def cubicIncidenceLinearEquiv (p : IncidenceIndex → K) (hp : Function.Injective p) :
    (Fin 4 → K) ≃ₗ[K] (Fin 4 → K) :=
  LinearEquiv.ofInjectiveOfFinrankEq (cubicIncidenceLinearMap p) (cubicIncidenceLinearMap_injective p hp) rfl

abbrev cubicCoefficientCoordinates (a : Fin 3 → K) (z : K) : Fin 4 → K :=
  Fin.snoc (α := fun _ => K) a z

theorem cubicIncidenceLinearEquiv_monic (p : IncidenceIndex → K) (hp : Function.Injective p) (a : Fin 3 → K) :
    cubicIncidenceLinearEquiv p hp (cubicCoefficientCoordinates a 1) = monicIncidenceVector p a := by
  funext j
  change (cubicPolynomial (cubicCoefficientCoordinates a 1)).eval (p (.inl j)) = _
  have h₀ : cubicCoefficientCoordinates a 1 (0 : Fin 4) = a 0 := by
    change Fin.snoc (α := fun _ => K) a (1 : K) (0 : Fin 3).castSucc = a 0
    rw [Fin.snoc_castSucc]
  have h₁ : cubicCoefficientCoordinates a 1 (1 : Fin 4) = a 1 := by
    change Fin.snoc (α := fun _ => K) a (1 : K) (1 : Fin 3).castSucc = a 1
    rw [Fin.snoc_castSucc]
  have h₂ : cubicCoefficientCoordinates a 1 (2 : Fin 4) = a 2 := by
    change Fin.snoc (α := fun _ => K) a (1 : K) (2 : Fin 3).castSucc = a 2
    rw [Fin.snoc_castSucc]
  have h₃ : cubicCoefficientCoordinates a 1 (3 : Fin 4) = 1 := by
    change Fin.snoc (α := fun _ => K) a (1 : K) (Fin.last 3) = 1
    rw [Fin.snoc_last]
  simp [cubicPolynomial,monicIncidenceVector,monicIncidenceCubic,h₀,h₁,h₂,h₃]

#print axioms monicIncidenceVector_interpolate
#print axioms branchQuarticPencil_monicIncidenceVector
#print axioms cubicIncidenceLinearEquiv_monic

end
end Mumford.CubicPlaneConfiguration
