import MumfordUpstream.CyclicPeriodPrimitiveIntervalGram
import MumfordUpstream.PrimitiveHermitianLatticeDeterminant

/-! The determinant of the actual compact primitive cup matrix in
quadratic coordinates is the square of its Hermitian determinant. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open Matrix Module Mumford.Cubic Mumford.CyclicPeriodField

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

private abbrev P := compactPeriodRationalPrimitiveProjector b p hp ζ hζ
private abbrev W := (P b p hp ζ hζ).range
private abbrev ψ := compactPrimitiveRationalCup b p hp ζ hζ
private abbrev ρ := compactPeriodPrimitiveDeckFieldAction b p hp ζ hζ
private abbrev J := ρ b p hp ζ hζ (primitiveDeckImaginary b)

/-- Use the negative imaginary generator in the second half of the
rational coordinate system to match the chosen order of the cup pairing. -/
def compactPrimitiveQuadraticCoordinates
    (e : Basis (Fin 6) (PrimitiveDeckField b) (W b p hp ζ hζ)) :
    Fin 6 ⊕ Fin 6 → W b p hp ζ hζ :=
  Sum.elim e (fun j => -(J b p hp ζ hζ (e j)))

def compactPrimitiveQuadraticCupGram
    (e : Basis (Fin 6) (PrimitiveDeckField b) (W b p hp ζ hζ)) :
    Matrix (Fin 6 ⊕ Fin 6) (Fin 6 ⊕ Fin 6) ℚ :=
  Matrix.of fun i j => ψ b p hp ζ hζ
    (compactPrimitiveQuadraticCoordinates b p hp ζ hζ e i)
    (compactPrimitiveQuadraticCoordinates b p hp ζ hζ e j)

private theorem imaginary_sq_apply (x : W b p hp ζ hζ) :
    (J b p hp ζ hζ) ((J b p hp ζ hζ) x) = (-primitiveDeckImaginarySquare b) • x := by
  let θ := primitiveDeckImaginary b
  let d := primitiveDeckImaginarySquare b
  change ρ b p hp ζ hζ θ (ρ b p hp ζ hζ θ x) = (-d) • x
  rw [← End.mul_apply, ← map_mul, ← pow_two, primitiveDeckImaginary_sq,
    ← map_neg, (ρ b p hp ζ hζ).commutes, Module.algebraMap_end_apply]

private theorem compactPrimitiveRationalCup_imaginary_both (x y : W b p hp ζ hζ) :
    ψ b p hp ζ hζ (J b p hp ζ hζ x) (J b p hp ζ hζ y) =
      primitiveDeckImaginarySquare b * ψ b p hp ζ hζ x y := by
  rw [compactPrimitiveRationalCup_imaginarySkew, imaginary_sq_apply]
  simp

private theorem deckImaginary_ne_zero (b : CoverType) : primitiveDeckImaginary b ≠ 0 := by
  intro h
  have he : algebraMap ℚ (PrimitiveDeckField b) (primitiveDeckImaginarySquare b) = 0 := by
    simpa [h] using (primitiveDeckImaginary_sq b).symm
  have hn : primitiveDeckImaginarySquare b ≠ 0 := by cases b <;> norm_num [primitiveDeckImaginarySquare]
  exact hn ((algebraMap ℚ (PrimitiveDeckField b)).injective (he.trans (map_zero _).symm))

private theorem deckImaginaryCoordinates_linearIndependent (b : CoverType) :
    LinearIndependent ℚ ![1, -primitiveDeckImaginary b] := by
  rw [linearIndependent_fin2]
  change -primitiveDeckImaginary b ≠ 0 ∧ ∀ a : ℚ, a • -primitiveDeckImaginary b ≠ 1
  refine ⟨neg_ne_zero.mpr (deckImaginary_ne_zero b), ?_⟩
  intro a h
  have he := congrArg (primitiveDeckConjugation b) h
  have hn : -(a • -primitiveDeckImaginary b) = 1 := by
    rw [Algebra.smul_def, map_mul, (primitiveDeckConjugation b).commutes, map_neg,
      primitiveDeckImaginary_conjugation, neg_neg, map_one, ← Algebra.smul_def] at he
    simpa only [smul_neg, neg_neg] using he
  rw [h] at hn
  norm_num at hn

private def deckImaginaryBasis (b : CoverType) : Basis (Fin 2) ℚ (PrimitiveDeckField b) :=
  basisOfLinearIndependentOfCardEqFinrank (deckImaginaryCoordinates_linearIndependent b)
    (by rw [primitiveDeckField_finrank, Fintype.card_fin])

private theorem deckImaginaryBasis_apply (b : CoverType) (i : Fin 2) :
    deckImaginaryBasis b i = (![1, -primitiveDeckImaginary b] : Fin 2 → PrimitiveDeckField b) i := by
  simp [deckImaginaryBasis]

private def quadraticCoordinateIndex : Fin 6 ⊕ Fin 6 ≃ Fin 2 × Fin 6 where
  toFun := Sum.elim (fun j => (0, j)) (fun j => (1, j))
  invFun := fun x => Fin.cases (Sum.inl x.2) (fun _ => Sum.inr x.2) x.1
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro ⟨i, j⟩; fin_cases i <;> rfl

/-- The quadratic coordinates constitute a rational basis of the
actual primitive Betti summand. -/
def compactPrimitiveQuadraticBasis
    (e : Basis (Fin 6) (PrimitiveDeckField b) (W b p hp ζ hζ)) :
    Basis (Fin 6 ⊕ Fin 6) ℚ (W b p hp ζ hζ) :=
  ((deckImaginaryBasis b).smulTower e).reindex quadraticCoordinateIndex.symm

theorem compactPrimitiveQuadraticBasis_apply
    (e : Basis (Fin 6) (PrimitiveDeckField b) (W b p hp ζ hζ)) (j : Fin 6 ⊕ Fin 6) :
    compactPrimitiveQuadraticBasis b p hp ζ hζ e j = compactPrimitiveQuadraticCoordinates b p hp ζ hζ e j := by
  rw [compactPrimitiveQuadraticBasis, Basis.reindex_apply, Equiv.symm_symm, Basis.smulTower_apply,
    deckImaginaryBasis_apply]
  cases j <;> simp [quadraticCoordinateIndex, compactPrimitiveQuadraticCoordinates,
    compactPrimitiveDeck_smul]

/-- In a quadratic coordinate basis the literal cup discriminant is a
square, with square root exactly the Hermitian determinant. -/
theorem compactPrimitiveQuadraticCupGram_det
    (e : Basis (Fin 6) (PrimitiveDeckField b) (W b p hp ζ hζ)) :
    algebraMap ℚ (PrimitiveDeckField b) (compactPrimitiveQuadraticCupGram b p hp ζ hζ e).det =
      (compactPrimitiveHermitianGram b p hp ζ hζ e).det ^ 2 := by
  let K := PrimitiveDeckField b
  let θ := primitiveDeckImaginary b
  let d := algebraMap ℚ K (primitiveDeckImaginarySquare b)
  let A : Matrix (Fin 6) (Fin 6) K := Matrix.of fun i j =>
    algebraMap ℚ K (ψ b p hp ζ hζ (J b p hp ζ hζ (e j)) (e i))
  let B : Matrix (Fin 6) (Fin 6) K := Matrix.of fun i j =>
    algebraMap ℚ K (ψ b p hp ζ hζ (e j) (e i))
  have ha (x y : W b p hp ζ hζ) :
      ψ b p hp ζ hζ (J b p hp ζ hζ x) y = ψ b p hp ζ hζ (J b p hp ζ hζ y) x := by
    rw [compactPrimitiveRationalCup_imaginarySkew b p hp ζ hζ x y,
      compactPrimitiveRationalCup_swap b p hp ζ hζ x (J b p hp ζ hζ y), neg_neg]
  have hA : A.transpose = A := by
    ext i j
    simp only [A, transpose_apply, of_apply]
    rw [ha (e i) (e j)]
  have hB : B.transpose = -B := by
    apply Matrix.ext
    intro i j
    change algebraMap ℚ K (ψ b p hp ζ hζ (e i) (e j)) =
      -algebraMap ℚ K (ψ b p hp ζ hζ (e j) (e i))
    rw [compactPrimitiveRationalCup_swap b p hp ζ hζ (e i) (e j), map_neg]
  have hGram : compactPrimitiveHermitianGram b p hp ζ hζ e = A + θ • B := rfl
  have hCup :
      (algebraMap ℚ K).mapMatrix (compactPrimitiveQuadraticCupGram b p hp ζ hζ e) =
        fromBlocks (-B) A (-A) (-(d • B)) := by
    apply Matrix.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · change algebraMap ℚ K (ψ b p hp ζ hζ (e i) (e j)) =
        -algebraMap ℚ K (ψ b p hp ζ hζ (e j) (e i))
      rw [compactPrimitiveRationalCup_swap b p hp ζ hζ (e i) (e j), map_neg]
    · change algebraMap ℚ K (ψ b p hp ζ hζ (e i) (-(J b p hp ζ hζ (e j)))) =
        algebraMap ℚ K (ψ b p hp ζ hζ (J b p hp ζ hζ (e j)) (e i))
      rw [map_neg (ψ b p hp ζ hζ (e i)),
        compactPrimitiveRationalCup_swap b p hp ζ hζ (e i) (J b p hp ζ hζ (e j)), neg_neg]
    · change algebraMap ℚ K (ψ b p hp ζ hζ (-(J b p hp ζ hζ (e i))) (e j)) =
        -algebraMap ℚ K (ψ b p hp ζ hζ (J b p hp ζ hζ (e j)) (e i))
      rw [map_neg (ψ b p hp ζ hζ), LinearMap.neg_apply, ha (e i) (e j), map_neg]
    · change algebraMap ℚ K (ψ b p hp ζ hζ (-(J b p hp ζ hζ (e i))) (-(J b p hp ζ hζ (e j)))) =
        -(d * algebraMap ℚ K (ψ b p hp ζ hζ (e j) (e i)))
      rw [map_neg (ψ b p hp ζ hζ), LinearMap.neg_apply,
        map_neg (ψ b p hp ζ hζ (J b p hp ζ hζ (e i))), neg_neg,
        compactPrimitiveRationalCup_imaginary_both,
        compactPrimitiveRationalCup_swap b p hp ζ hζ (e i) (e j),
        mul_neg, map_neg, map_mul]
  have hd : θ * θ = -d := by
    rw [← pow_two]
    exact primitiveDeckImaginary_sq b
  rw [RingHom.map_det, hCup, hGram]
  exact PrimitiveHermitianLatticeDeterminant.det_alternatingTraceBlocks θ d
    (deckImaginary_ne_zero b) hd A B hA hB

#print axioms compactPrimitiveQuadraticCupGram_det
#print axioms compactPrimitiveQuadraticBasis_apply

end

end MumfordUpstream.CyclicPeriodCompactCurve
