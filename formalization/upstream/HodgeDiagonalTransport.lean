import MumfordUpstream.HodgeStabilizer

/-! # Rational Hodge group membership under a diagonal action -/

namespace Mumford.HodgeCircle

open Matrix Module OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM

noncomputable section

variable {U V ι κ : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ]

private def diagonalPolynomial :
    MvPolynomial ((κ × ι) × (κ × ι)) ℚ →ₐ[ℚ] MvPolynomial (ι × ι) ℚ :=
  MvPolynomial.aeval (fun (ij : (κ × ι) × (κ × ι)) =>
    if ij.1.1 = ij.2.1 then MvPolynomial.X (ij.1.2, ij.2.2) else 0)

omit [Fintype ι] [LinearOrder ι] [Fintype κ] in
private theorem eval_diagonalPolynomial (A : Matrix ι ι ℂ) (B : Matrix (κ × ι) (κ × ι) ℂ)
    (hB : ∀ i j, B i j = if i.1 = j.1 then A i.2 j.2 else 0)
    (q : MvPolynomial ((κ × ι) × (κ × ι)) ℚ) :
    MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) (fun ij : ι × ι => A ij.1 ij.2) (diagonalPolynomial q) =
      MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) (fun ij : (κ × ι) × (κ × ι) => B ij.1 ij.2) q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [diagonalPolynomial]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    simp only [map_mul, hp, MvPolynomial.eval₂Hom_X']
    have h := hB k.1 k.2
    unfold diagonalPolynomial
    rw [MvPolynomial.aeval_X, h]
    split <;> simp

/-- Exact rational block-diagonal coordinates let a diagonal group
homomorphism carry the algebraic Hodge group of weight one into that of
the repeated representation. This follows from polynomial minimality. -/
theorem diagonalHom_mem_hodge_group
    [LinearOrder (κ × ι)]
    (H : WeightOneHodgeStructure U) (J : WeightOneHodgeStructure V)
    (b : Basis ι ℚ U) (d : Basis (κ × ι) ℚ V)
    (θ : (Complexification U ≃ₗ[ℂ] Complexification U) →*
      (Complexification V ≃ₗ[ℂ] Complexification V))
    (hMatrix : ∀ T (i j : κ × ι), endomorphismMatrix (d.baseChange ℂ) (θ T).toLinearMap i j =
      if i.1 = j.1 then endomorphismMatrix (b.baseChange ℂ) T.toLinearMap i.2 j.2 else 0)
    (hCircle : ∀ z : ℂˣ, θ (weightOneEquiv H z) = weightOneEquiv J z)
    {T : Complexification U ≃ₗ[ℂ] Complexification U}
    (hT : T ∈ rationalAlgebraicHodgeGroup H b) : θ T ∈ rationalAlgebraicHodgeGroup J d := by
  let := H.finiteDimensional
  let := J.finiteDimensional
  let K := (rationalAlgebraicHodgeGroup J d).comap θ
  have hK : IsRationalAlgebraic b K := by
    obtain ⟨P, hP⟩ := rationalAlgebraicHodgeGroup_isRationalAlgebraic J d
    refine ⟨diagonalPolynomial '' P, fun a => ?_⟩
    change θ a ∈ rationalAlgebraicHodgeGroup J d ↔ _
    rw [hP]
    constructor
    · rintro ha _ ⟨f, hf, rfl⟩
      exact (eval_diagonalPolynomial _ _ (hMatrix a) f).trans (ha f hf)
    · intro ha f hf
      exact (eval_diagonalPolynomial _ _ (hMatrix a) f).symm.trans (ha _ ⟨f, hf, rfl⟩)
  apply rationalAlgebraicHodgeGroup_le H b hK _ hT
  intro z
  change θ (weightOneEquiv H z) ∈ rationalAlgebraicHodgeGroup J d
  rw [hCircle]
  exact weightOneEquiv_mem_rationalAlgebraicHodgeGroup J d z

#print axioms diagonalHom_mem_hodge_group

end

end Mumford.HodgeCircle
