import Mumford.CubicIncidenceOpen

/-!
# The complete Jacobian classification in the projective charts

The equation is cubic in the five fibre coordinates. The derivative
in the base direction is cubic, and the other partial derivatives
are quadratic. Nonzero rescaling of a fibre vector therefore preserves
the Jacobian vanishing condition in either chart.
-/

namespace Mumford.Cubic

open MvPolynomial

noncomputable section

variable {K : Type*} [Field K]

private theorem scaledCubicEquation_rescale (h e b f x z u : K) :
    scaledCubicEquation h (u * e) (u * b) (u * f) (u * x) (u * z) =
      u ^ 3 * scaledCubicEquation h e b f x z := by
  unfold scaledCubicEquation
  ring

private theorem scaledCubicInfinity_rescale (k e b f x z u : K) :
    scaledCubicInfinity k (u * e) (u * b) (u * f) (u * x) (u * z) =
      u ^ 3 * scaledCubicInfinity k e b f x z := by
  unfold scaledCubicInfinity
  ring

private theorem finitePartialDerivative_rescale (j : Fin 6) (h e b f x z u : K) :
    finitePartialDerivative j ![h, u * e, u * b, u * f, u * x, u * z] =
      u ^ (if j = 0 then 3 else 2) * finitePartialDerivative j ![h, e, b, f, x, z] := by
  fin_cases j <;>
    simp [finitePartialDerivative, scaledCubicEquation, pderiv_ofNat, smul_eq_mul] <;> ring

private theorem infinityPartialDerivative_rescale (j : Fin 6) (k e b f x z u : K) :
    infinityPartialDerivative j ![k, u * e, u * b, u * f, u * x, u * z] =
      u ^ (if j = 0 then 3 else 2) * infinityPartialDerivative j ![k, e, b, f, x, z] := by
  fin_cases j <;>
    simp [infinityPartialDerivative, scaledCubicInfinity, pderiv_ofNat, smul_eq_mul] <;> ring

theorem finiteJacobian_rescale_iff (h e b f x z u : K) (hu : u ≠ 0) :
    FiniteJacobianVanishing ![h, u * e, u * b, u * f, u * x, u * z] ↔
      FiniteJacobianVanishing ![h, e, b, f, x, z] := by
  change (scaledCubicEquation h (u * e) (u * b) (u * f) (u * x) (u * z) = 0 ∧
      ∀ j, finitePartialDerivative j ![h, u * e, u * b, u * f, u * x, u * z] = 0) ↔
    (scaledCubicEquation h e b f x z = 0 ∧ ∀ j, finitePartialDerivative j ![h, e, b, f, x, z] = 0)
  have hp (n : ℕ) : u ^ n ≠ 0 := pow_ne_zero n hu
  simp only [scaledCubicEquation_rescale, finitePartialDerivative_rescale, mul_eq_zero, hp, false_or]

theorem infinityJacobian_rescale_iff (k e b f x z u : K) (hu : u ≠ 0) :
    InfinityJacobianVanishing ![k, u * e, u * b, u * f, u * x, u * z] ↔
      InfinityJacobianVanishing ![k, e, b, f, x, z] := by
  change (scaledCubicInfinity k (u * e) (u * b) (u * f) (u * x) (u * z) = 0 ∧
      ∀ j, infinityPartialDerivative j ![k, u * e, u * b, u * f, u * x, u * z] = 0) ↔
    (scaledCubicInfinity k e b f x z = 0 ∧
      ∀ j, infinityPartialDerivative j ![k, e, b, f, x, z] = 0)
  have hp (n : ℕ) : u ^ n ≠ 0 := pow_ne_zero n hu
  simp only [scaledCubicInfinity_rescale, infinityPartialDerivative_rescale, mul_eq_zero, hp, false_or]

private theorem some_fibre_coordinate_nonzero (e b f x z : K)
    (h : (![e, b, f, x, z] : Fin 5 → K) ≠ 0) :
    e ≠ 0 ∨ b ≠ 0 ∨ f ≠ 0 ∨ x ≠ 0 ∨ z ≠ 0 := by
  by_contra! hzero
  apply h
  funext i
  obtain ⟨he, hb, hf, hx, hz⟩ := hzero
  fin_cases i <;> simp [he, hb, hf, hx, hz]

variable [CharZero K]

theorem finiteJacobian_e_zero_nonsingular_all (h b f x z : K)
    (hproj : (![0, b, f, x, z] : Fin 5 → K) ≠ 0) :
    ¬ FiniteJacobianVanishing ![h, 0, b, f, x, z] := by
  intro hs
  by_cases hb : b = 0
  · by_cases hf : f = 0
    · by_cases hx : x = 0
      · subst b f x
        have hz : z ≠ 0 := by
          intro hz
          apply hproj
          subst z
          funext i
          fin_cases i <;> rfl
        exact finiteBoundary_remaining_smooth h z hz hs
      · have hj := (finiteJacobian_rescale_iff h 0 b f x z x⁻¹ (inv_ne_zero hx)).mpr hs
        have hj' : FiniteJacobianVanishing ![h, 0, x⁻¹ * b, x⁻¹ * f, 1, x⁻¹ * z] := by
          simpa only [mul_zero, inv_mul_cancel₀ hx] using hj
        exact finiteJacobian_e_zero_nonsingular h _ _ _ _ (Or.inr (Or.inr (Or.inl rfl))) hj'
    · have hj := (finiteJacobian_rescale_iff h 0 b f x z f⁻¹ (inv_ne_zero hf)).mpr hs
      have hj' : FiniteJacobianVanishing ![h, 0, f⁻¹ * b, 1, f⁻¹ * x, f⁻¹ * z] := by
        simpa only [mul_zero, inv_mul_cancel₀ hf] using hj
      exact finiteJacobian_e_zero_nonsingular h _ _ _ _ (Or.inr (Or.inl rfl)) hj'
  · have hj := (finiteJacobian_rescale_iff h 0 b f x z b⁻¹ (inv_ne_zero hb)).mpr hs
    have hj' : FiniteJacobianVanishing ![h, 0, 1, b⁻¹ * f, b⁻¹ * x, b⁻¹ * z] := by
      simpa only [mul_zero, inv_mul_cancel₀ hb] using hj
    exact finiteJacobian_e_zero_nonsingular h _ _ _ _ (Or.inl rfl) hj'

theorem infinityJacobian_k_zero_nonsingular_all (e b f x z : K)
    (hproj : (![e, b, f, x, z] : Fin 5 → K) ≠ 0) :
    ¬ InfinityJacobianVanishing ![0, e, b, f, x, z] := by
  intro hs
  rcases some_fibre_coordinate_nonzero e b f x z hproj with he | hb | hf | hx | hz
  · have hj := (infinityJacobian_rescale_iff 0 e b f x z e⁻¹ (inv_ne_zero he)).mpr hs
    have hj' : InfinityJacobianVanishing ![0, 1, e⁻¹ * b, e⁻¹ * f, e⁻¹ * x, e⁻¹ * z] := by
      simpa only [inv_mul_cancel₀ he] using hj
    exact infinityJacobian_k_zero_nonsingular _ _ _ _ _ (Or.inl rfl) hj'
  · have hj := (infinityJacobian_rescale_iff 0 e b f x z b⁻¹ (inv_ne_zero hb)).mpr hs
    have hj' : InfinityJacobianVanishing ![0, b⁻¹ * e, 1, b⁻¹ * f, b⁻¹ * x, b⁻¹ * z] := by
      simpa only [inv_mul_cancel₀ hb] using hj
    exact infinityJacobian_k_zero_nonsingular _ _ _ _ _ (Or.inr (Or.inl rfl)) hj'
  · have hj := (infinityJacobian_rescale_iff 0 e b f x z f⁻¹ (inv_ne_zero hf)).mpr hs
    have hj' : InfinityJacobianVanishing ![0, f⁻¹ * e, f⁻¹ * b, 1, f⁻¹ * x, f⁻¹ * z] := by
      simpa only [inv_mul_cancel₀ hf] using hj
    exact infinityJacobian_k_zero_nonsingular _ _ _ _ _ (Or.inr (Or.inr (Or.inl rfl))) hj'
  · have hj := (infinityJacobian_rescale_iff 0 e b f x z x⁻¹ (inv_ne_zero hx)).mpr hs
    have hj' : InfinityJacobianVanishing ![0, x⁻¹ * e, x⁻¹ * b, x⁻¹ * f, 1, x⁻¹ * z] := by
      simpa only [inv_mul_cancel₀ hx] using hj
    exact infinityJacobian_k_zero_nonsingular _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hj'
  · have hj := (infinityJacobian_rescale_iff 0 e b f x z z⁻¹ (inv_ne_zero hz)).mpr hs
    have hj' : InfinityJacobianVanishing ![0, z⁻¹ * e, z⁻¹ * b, z⁻¹ * f, z⁻¹ * x, 1] := by
      simpa only [inv_mul_cancel₀ hz] using hj
    exact infinityJacobian_k_zero_nonsingular _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) hj'

theorem finiteJacobian_projective_iff (h e b f x z : K)
    (hproj : (![e, b, f, x, z] : Fin 5 → K) ≠ 0) :
    FiniteJacobianVanishing ![h, e, b, f, x, z] ↔
      (e ≠ 0 ∧ h = 0 ∧ b = 0 ∧ f = 0 ∧ x = 0 ∧ z = 0) ∨
      (e ≠ 0 ∧ h = -5 ∧ b = 0 ∧ f = -e ∧ x = e ∧ z = 0) := by
  constructor
  · intro hs
    by_cases he : e = 0
    · subst e
      exact False.elim (finiteJacobian_e_zero_nonsingular_all h b f x z hproj hs)
    · have hj := (finiteJacobian_rescale_iff h e b f x z e⁻¹ (inv_ne_zero he)).mpr hs
      have hj' : FiniteJacobianVanishing ![h, 1, e⁻¹ * b, e⁻¹ * f, e⁻¹ * x, e⁻¹ * z] := by
        simpa only [inv_mul_cancel₀ he] using hj
      rcases (finiteJacobian_e_one_iff_all _ _ _ _ _).mp hj' with
        ⟨hx, hz, hh, hb, hf⟩ | ⟨hx, hz, hh, hb, hf⟩
      · exact Or.inl ⟨he, hh, (mul_eq_zero.mp hb).resolve_left (inv_ne_zero he),
          (mul_eq_zero.mp hf).resolve_left (inv_ne_zero he),
          (mul_eq_zero.mp hx).resolve_left (inv_ne_zero he),
          (mul_eq_zero.mp hz).resolve_left (inv_ne_zero he)⟩
      · have hf' : f = -e := by
          have H := congrArg (fun x : K => e * x) hf
          simpa [← mul_assoc, mul_inv_cancel₀ he] using H
        have hx' : x = e := by
          have H := congrArg (fun x : K => e * x) hx
          simpa [← mul_assoc, mul_inv_cancel₀ he] using H
        exact Or.inr ⟨he, hh, (mul_eq_zero.mp hb).resolve_left (inv_ne_zero he),
          hf', hx', (mul_eq_zero.mp hz).resolve_left (inv_ne_zero he)⟩
  · rintro (⟨he, hh, hb, hf, hx, hz⟩ | ⟨he, hh, hb, hf, hx, hz⟩)
    · rw [hh, hb, hf, hx, hz]
      simpa using (finiteJacobian_rescale_iff 0 1 0 0 0 0 e he).mpr jacobian_o0
    · rw [hh, hb, hf, hx, hz]
      simpa using (finiteJacobian_rescale_iff (-5) 1 0 (-1) 1 0 e he).mpr jacobian_o1

end

end Mumford.Cubic
