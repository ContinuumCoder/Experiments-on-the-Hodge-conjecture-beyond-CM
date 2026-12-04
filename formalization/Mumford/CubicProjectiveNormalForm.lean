import Mumford.AnalyticCriticalPullback

/-! # Transverse coordinates on every standard projective patch -/

namespace Mumford.Cubic

open MvPolynomial

noncomputable section

abbrev ProjectivePatchIndex (p : Fin 5) := {j : Fin 6 // j ≠ p.succ}

def dehomogenizedLift (p : Fin 5) (x : ProjectivePatchIndex p → ℂ) (j : Fin 6) : ℂ :=
  if h : j = p.succ then 1 else x ⟨j, h⟩

private def dehomogenizedDirection (p : Fin 5) : (ProjectivePatchIndex p → ℂ) →L[ℂ] (Fin 6 → ℂ) :=
  ContinuousLinearMap.pi fun j : Fin 6 =>
    if h : j = p.succ then 0 else ContinuousLinearMap.proj ⟨j, h⟩

private theorem dehomogenizedLift_hasStrictFDerivAt (p : Fin 5) (x : ProjectivePatchIndex p → ℂ) :
    HasStrictFDerivAt (dehomogenizedLift p) (dehomogenizedDirection p) x := by
  have h : dehomogenizedLift p = fun y => dehomogenizedDirection p y + Pi.single p.succ 1 := by
    funext y j
    by_cases hj : j = p.succ <;> simp [dehomogenizedLift, dehomogenizedDirection, hj, Pi.single_eq_of_ne]
  rw [h]
  exact (dehomogenizedDirection p).hasStrictFDerivAt.add_const _

private theorem dehomogenizedDirection_single (p : Fin 5) (i : ProjectivePatchIndex p) :
    dehomogenizedDirection p (Pi.single i 1) = Pi.single i.val 1 := by
  funext j
  by_cases h : j = p.succ
  · subst j
    simp [dehomogenizedDirection, Pi.single_eq_of_ne i.property.symm]
  · simp [dehomogenizedDirection, h, Pi.single_apply, Subtype.ext_iff]

private theorem exists_nonzero_partial_off_pivot (p : Fin 5)
    (v : Fin 6 → ℂ) (d : Fin 6 → ℂ) (hp : v p.succ = 1)
    (heuler : ∑ j : Fin 5, v j.succ * d j.succ = 0) (hfull : ¬ ∀ j, d j = 0) :
    ∃ j : ProjectivePatchIndex p, d j.val ≠ 0 := by
  by_contra! h
  have hn (j : Fin 5) (hj : j ≠ p) : d j.succ = 0 := h ⟨j.succ, fun he => hj (Fin.succ_injective _ he)⟩
  have hp' : (∑ j : Fin 5, v j.succ * d j.succ) = v p.succ * d p.succ := by
    apply Finset.sum_eq_single p
    · intro j _ hj
      rw [hn j hj, mul_zero]
    · simp
  have hd : d p.succ = 0 := by simpa [hp] using hp'.symm.trans heuler
  apply hfull
  intro j
  by_cases hj : j = p.succ
  · rw [hj, hd]
  · exact h ⟨j, hj⟩

/-- On a projective chart, the vanishing of all partial derivatives
can be checked by the derivative of the dehomogenized polynomial at
a zero of the Euler expression. -/
theorem dehomogenizedPolynomial_fderiv_zero_iff (p : Fin 5) (P : MvPolynomial (Fin 6) ℂ)
    (x : ProjectivePatchIndex p → ℂ)
    (heuler : ∑ j : Fin 5, dehomogenizedLift p x j.succ * eval (dehomogenizedLift p x) (pderiv j.succ P) = 0) :
    fderiv ℂ (fun y => eval (dehomogenizedLift p y) P) x = 0 ↔
      ∀ j : Fin 6, eval (dehomogenizedLift p x) (pderiv j P) = 0 := by
  constructor
  · intro h
    by_contra hfull
    let v := dehomogenizedLift p x
    let d (j : Fin 6) := eval v (pderiv j P)
    have hp : v p.succ = 1 := by simp [v, dehomogenizedLift]
    obtain ⟨i, hi⟩ := exists_nonzero_partial_off_pivot p v d hp heuler hfull
    obtain ⟨L, hL, hLi⟩ := exists_strictDerivative_eval P v
    rw [(hL.comp x (dehomogenizedLift_hasStrictFDerivAt p x)).hasFDerivAt.fderiv] at h
    have he := congrArg (fun M : (ProjectivePatchIndex p → ℂ) →L[ℂ] ℂ => M (Pi.single i 1)) h
    apply hi
    simpa only [ContinuousLinearMap.comp_apply, dehomogenizedDirection_single, hLi, zero_apply] using he
  · intro h
    simpa only [ContinuousLinearMap.zero_comp, Function.comp_def] using
      ((eval_hasFDerivAt_zero_of_partials P (dehomogenizedLift p x) h).comp x
        (dehomogenizedLift_hasStrictFDerivAt p x).hasFDerivAt).fderiv

/-- After normalizing a nonzero projective coordinate, any nonzero derivative
of a fiber-homogeneous equation gives a transverse coordinate on the chart. -/
theorem dehomogenizedPolynomial_localNormalForm (p : Fin 5) (P : MvPolynomial (Fin 6) ℂ)
    (x : ProjectivePatchIndex p → ℂ)
    (heuler : ∑ j : Fin 5, dehomogenizedLift p x j.succ * eval (dehomogenizedLift p x) (pderiv j.succ P) = 0)
    (hfull : ¬ ∀ j : Fin 6, eval (dehomogenizedLift p x) (pderiv j P) = 0) :
    ∃ i : ProjectivePatchIndex p, ∃ e : OpenPartialHomeomorph (ProjectivePatchIndex p → ℂ)
      (ProjectivePatchIndex p → ℂ), x ∈ e.source ∧ ∀ y, e y i = eval (dehomogenizedLift p y) P := by
  let v := dehomogenizedLift p x
  let d (j : Fin 6) := eval v (pderiv j P)
  have hp : v p.succ = 1 := by simp [v, dehomogenizedLift]
  obtain ⟨i, hi⟩ := exists_nonzero_partial_off_pivot p v d hp heuler hfull
  obtain ⟨L, hL, hLi⟩ := exists_strictDerivative_eval P v
  have h : (L.comp (dehomogenizedDirection p)) (Pi.single i 1) ≠ 0 := by
    change L (dehomogenizedDirection p (Pi.single i 1)) ≠ 0
    rw [dehomogenizedDirection_single, hLi]
    exact hi
  obtain ⟨e, he, hh⟩ := transverseCoordinate_localNormalForm x i
    (hL.comp x (dehomogenizedLift_hasStrictFDerivAt p x)) h
  exact ⟨i, e, he, hh⟩

theorem finiteEquation_fibreEuler (v : Fin 6 → ℂ) :
    ∑ j : Fin 5, v j.succ * finitePartialDerivative j.succ v =
      3 * scaledCubicEquation (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  simp [Fin.sum_univ_succ, finitePartialDerivative, scaledCubicEquation, pderiv_ofNat, smul_eq_mul]
  ring

theorem infinityEquation_fibreEuler (v : Fin 6 → ℂ) :
    ∑ j : Fin 5, v j.succ * infinityPartialDerivative j.succ v =
      3 * scaledCubicInfinity (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  simp [Fin.sum_univ_succ, infinityPartialDerivative, scaledCubicInfinity, pderiv_ofNat, smul_eq_mul]
  ring

end

end Mumford.Cubic
