import Mumford.CubicNewtonCorrectionCenter

/-! The covering involution preserves the exact polarized Newton center,
including its quadratic coordinate correction. -/

namespace Mumford.Cubic.Toric

open MvPolynomial
open Mumford.CubicPlaneConfiguration

noncomputable section

set_option maxHeartbeats 1200000

def deckCoordinate (p : Fin 5) (x : Fin 5 → ℂ) (i : Fin 5) : ℂ :=
  if i = p then -x i else x i

def deckPolynomial (p : Fin 5) : NewtonAmbientRing →ₐ[ℂ] NewtonAmbientRing :=
  aeval (fun i => if i = p then -X i else X i)

@[simp] theorem deckPolynomial_X (p i : Fin 5) :
    deckPolynomial p (X i) = if i = p then -X i else X i :=
  aeval_X _ _

theorem deckPolynomial_involutive (p : Fin 5) : Function.Involutive (deckPolynomial p) := by
  have h : (deckPolynomial p).comp (deckPolynomial p) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    by_cases hi : i = p <;> simp [deckPolynomial_X, hi]
  exact DFunLike.congr_fun h

theorem eval_deckPolynomial (p : Fin 5) (x : Fin 5 → ℂ) (f : NewtonAmbientRing) :
    eval x (deckPolynomial p f) = eval (deckCoordinate p x) f := by
  have h : (eval x).comp (deckPolynomial p).toRingHom = eval (deckCoordinate p x) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [deckPolynomial]
    · intro i
      change eval x (deckPolynomial p (X i)) = eval (deckCoordinate p x) (X i)
      by_cases hi : i = p <;> simp [deckPolynomial_X, deckCoordinate, hi]
  exact RingHom.congr_fun h f

private theorem deckPolynomial_monomial (p : Fin 5) (a : Fin 5 →₀ ℕ) :
    deckPolynomial p (monomial a (1 : ℂ)) =
      C (a.prod (fun i n => (if i = p then (-1 : ℂ) else 1) ^ n)) * monomial a 1 := by
  apply MvPolynomial.funext
  intro x
  rw [eval_deckPolynomial, map_mul, eval_C, eval_monomial, eval_monomial]
  simp only [one_mul]
  unfold Finsupp.prod
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← mul_pow]
  by_cases hi : i = p <;> simp [deckCoordinate, hi]

private theorem deckPolynomial_ample_ideal_le (p : Fin 5) :
    ampleMonomialIdeal ≤ ampleMonomialIdeal.comap (deckPolynomial p).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨g, rfl⟩
  change deckPolynomial p (ampleGeneratorMonomial g) ∈ ampleMonomialIdeal
  let a := Finsupp.equivFunOnFinite.symm (fun j => (ampleGeneratorCharacter g j).toNat)
  change deckPolynomial p (monomial a 1) ∈ ampleMonomialIdeal
  rw [deckPolynomial_monomial]
  exact Ideal.mul_mem_left ampleMonomialIdeal _ (ampleGeneratorMonomial_mem g)

theorem deckPolynomial_mem_ample_ideal (p : Fin 5) (f : NewtonAmbientRing) :
    deckPolynomial p f ∈ ampleMonomialIdeal ↔ f ∈ ampleMonomialIdeal := by
  constructor
  · intro h
    have hx := deckPolynomial_ample_ideal_le p h
    change deckPolynomial p (deckPolynomial p f) ∈ ampleMonomialIdeal at hx
    rwa [deckPolynomial_involutive p f] at hx
  · intro h
    exact deckPolynomial_ample_ideal_le p h

private abbrev z := variableIndex NewtonVariable.z

private theorem deckPolynomial_rename_branch (f : BranchPolynomial ℂ) :
    deckPolynomial z (rename branchNewtonIndex f) = rename branchNewtonIndex f := by
  have h : (deckPolynomial z).comp (rename branchNewtonIndex) = rename branchNewtonIndex := by
    apply MvPolynomial.algHom_ext
    intro i
    change deckPolynomial z (rename branchNewtonIndex (X i)) = rename branchNewtonIndex (X i)
    rw [rename_X, deckPolynomial_X, ite_eq_right]
    fin_cases i <;> decide
  exact DFunLike.congr_fun h f

/-- The covering sign in the normalized coordinates commutes with the
quadratic substitution, which involves the branch variables alone. -/
theorem deckPolynomial_newtonCorrection (D : Fin 4 → BranchPolynomial ℂ) :
    (deckPolynomial z).comp (newtonCorrection D) = (newtonCorrection D).comp (deckPolynomial z) := by
  have h (i : Fin 5) : deckPolynomial z (newtonCorrectionVector D i) = newtonCorrectionVector D i := by
    fin_cases i <;> simp [newtonCorrectionVector, deckPolynomial_rename_branch]
  apply MvPolynomial.algHom_ext
  intro i
  change deckPolynomial z (newtonCorrection D (X i)) = newtonCorrection D (deckPolynomial z (X i))
  by_cases hi : i = z
  · subst i
    rw [newtonCorrection_apply_z, deckPolynomial_X, ite_eq_left rfl, map_neg, newtonCorrection_apply_z]
  · have hc : newtonCorrection D (X i) = X i + newtonCorrectionVector D i := aeval_X _ _
    rw [deckPolynomial_X, ite_eq_right hi, hc, map_add, deckPolynomial_X, ite_eq_right hi, h]

/-- Invariance holds for the thickened center, before passing to its
radical or localizing at the origin. -/
theorem correctedOriginCenter_comap_deckPolynomial (D : Fin 4 → BranchPolynomial ℂ) :
    (correctedOriginCenter D).comap (deckPolynomial z).toRingHom = correctedOriginCenter D := by
  ext f
  change newtonCorrection D (deckPolynomial z f) ∈ ampleMonomialIdeal ↔
    newtonCorrection D f ∈ ampleMonomialIdeal
  have h := DFunLike.congr_fun (deckPolynomial_newtonCorrection D) f
  change deckPolynomial z (newtonCorrection D f) = newtonCorrection D (deckPolynomial z f) at h
  rw [← h, deckPolynomial_mem_ample_ideal]

#print axioms correctedOriginCenter_comap_deckPolynomial

end

end Mumford.Cubic.Toric
