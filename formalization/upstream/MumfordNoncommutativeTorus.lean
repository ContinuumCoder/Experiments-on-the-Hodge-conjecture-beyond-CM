import MumfordUpstream.HodgeConjugateTori
import MumfordUpstream.MumfordGeneratedTori
import MumfordUpstream.MumfordActiveGauge

/-! # The rank-one witness from one transported Hodge torus -/

namespace Mumford.HodgeCircle

open Module Matrix Mumford.PowerTensorCoordinates Mumford.RankOneTorusContraction
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM
open scoped MatrixGroups

noncomputable section

set_option maxHeartbeats 1600000

private abbrev SL₂ := SL(2, ℂ)

variable {U ι α : Type*} [AddCommGroup U] [Module ℚ U]
  [Fintype ι] [LinearOrder ι] [Fintype α] [DecidableEq α]

private theorem diagonal_commutes (z : ℂˣ) (g : SL₂) (h₀ : g.val 0 1 = 0) (h₁ : g.val 1 0 = 0) :
    Commute (diagonalUnit z) g := by
  apply Subtype.ext
  change (diagonalUnit z).val * g.val = g.val * (diagonalUnit z).val
  rw [SpecialLinearGroup.diag2_coe]
  ext i j
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [h₀, h₁, mul_comm]

private theorem active_commutes (active : Fin 3) (z : ℂˣ) (g : Fin 3 → SL₂)
    (h₀ : (g active).val 0 1 = 0) (h₁ : (g active).val 1 0 = 0) :
    Commute (Pi.mulSingle active (diagonalUnit z)) g := by
  funext j
  change (Pi.mulSingle active (diagonalUnit z) : Fin 3 → SL₂) j * g j =
    g j * (Pi.mulSingle active (diagonalUnit z) : Fin 3 → SL₂) j
  by_cases h : j = active
  · subst j
    rw [Pi.mulSingle_eq_same]
    exact diagonal_commutes z _ h₀ h₁
  · simp [Pi.mulSingle_eq_of_ne h]

private theorem commutes_rational_matrix (b₀ : Basis ι ℚ U)
    {f g : Complexification U ≃ₗ[ℂ] Complexification U} (hfg : Commute f g) :
    Commute (endomorphismMatrix (b₀.baseChange ℂ) f.toLinearMap)
      (endomorphismMatrix (b₀.baseChange ℂ) g.toLinearMap) := by
  let m := LinearMap.toMatrixAlgEquiv (b₀.baseChange ℂ)
  have he (f : Complexification U ≃ₗ[ℂ] Complexification U) :
      m f.toLinearMap = endomorphismMatrix (b₀.baseChange ℂ) f.toLinearMap := by
    ext i j
    exact LinearMap.toMatrixAlgEquiv_apply _ _ _ _
  rw [← he, ← he]
  apply Commute.map _ m
  exact congrArg LinearEquiv.toLinearMap hfg

private def tensorCoordinateMatrix (b₀ : Basis ι ℚ U)
    (b : Basis (α × FactorWord) ℂ (Complexification U)) (g : Fin 3 → SL₂) : Matrix ι ι ℂ :=
  endomorphismMatrix (b₀.baseChange ℂ) (tensorStandardRepresentation b g).toLinearMap

private def circleCoordinateMatrix (H : WeightOneHodgeStructure U) (b₀ : Basis ι ℚ U) (z : ℂˣ) : Matrix ι ι ℂ :=
  endomorphismMatrix (b₀.baseChange ℂ) (weightOneAction H z)

private theorem tensor_mem_of_circleCoordinate (H : WeightOneHodgeStructure U) (b₀ : Basis ι ℚ U)
    (b : Basis (α × FactorWord) ℂ (Complexification U)) (σ : ℂ ≃ₐ[ℚ] ℂ) (g : Fin 3 → SL₂) (z : ℂˣ)
    (h : σ.toRingHom.mapMatrix (circleCoordinateMatrix H b₀ z) = tensorCoordinateMatrix b₀ b g) :
    g ∈ splitStandardPreimage H b₀ b := by
  let := H.finiteDimensional
  change tensorStandardRepresentation b g ∈ rationalAlgebraicHodgeGroup H b₀
  have h' (i j : ι) : tensorCoordinateMatrix b₀ b g i j = σ (circleCoordinateMatrix H b₀ z i j) :=
    congrArg (fun A : Matrix ι ι ℂ => A i j) h.symm
  exact rationalAlgebraicHodgeGroup_mem_of_galois_matrix H b₀ σ (T := weightOneEquiv H z)
    (S := tensorStandardRepresentation b g) h' (weightOneEquiv_mem_rationalAlgebraicHodgeGroup H b₀ z)

private theorem conjugateCircle_has_offDiagonal (H : WeightOneHodgeStructure U) (b₀ : Basis ι ℚ U)
    (b : Basis (α × FactorWord) ℂ (Complexification U)) (active : Fin 3)
    (hBasis : ∀ i x, b (i, x) ∈ H.signSubspace (decide (x active = 0))) (g : Fin 3 → SL₂) (z : ℂˣ)
    (hComm : ¬ Commute (circleCoordinateMatrix H b₀ z) (tensorCoordinateMatrix b₀ b g)) :
    (g active).val 0 1 ≠ 0 ∨ (g active).val 1 0 ≠ 0 := by
  by_contra! hDiag
  apply hComm
  have hCircle : tensorStandardRepresentation b (Pi.mulSingle active (diagonalUnit z)) = weightOneEquiv H z :=
    tensorStandardRepresentation_active_eq_weightOneEquiv H b active hBasis z
  have h : Commute (tensorStandardRepresentation b (Pi.mulSingle active (diagonalUnit z)))
      (tensorStandardRepresentation b g) :=
    (active_commutes active z g hDiag.1 hDiag.2).map (tensorStandardRepresentation b)
  rw [hCircle] at h
  exact commutes_rational_matrix b₀ (f := weightOneEquiv H z) (g := tensorStandardRepresentation b g) h

/-- The noncommutative rational Hodge group forces a mixed row in the
active coordinate when its coefficient-conjugate torus images lift to
continuous one-parameter groups in the split tensor model. The equality
of image sets allows the semilinear automorphism to reparametrize the torus. -/
theorem mixedHodgeRow_of_noncommutativeHodgeGroup (H : WeightOneHodgeStructure U)
    (b₀ : Basis ι ℚ U) (b : Basis (α × FactorWord) ℂ (Complexification U)) (active : Fin 3)
    (hBasis : ∀ i x, b (i, x) ∈ H.signSubspace (decide (x active = 0)))
    (ρ : (ℂ ≃ₐ[ℚ] ℂ) → ℂˣ →* (Fin 3 → SL₂)) (hρ : ∀ σ, Continuous (ρ σ))
    (hCoordinates : ∀ σ : ℂ ≃ₐ[ℚ] ℂ,
      Set.range (tensorCoordinateMatrix b₀ b ∘ ρ σ) =
        Set.range (σ.toRingHom.mapMatrix ∘ circleCoordinateMatrix H b₀))
    (hNoncomm : ¬ ∀ f ∈ rationalAlgebraicHodgeGroup H b₀,
      ∀ g ∈ rationalAlgebraicHodgeGroup H b₀, Commute f g) :
    ∃ g ∈ splitStandardPreimage H b₀ b,
      (g active).val 1 0 * (g active).val 1 1 ≠ 0 ∨
        (g active).val 0 0 * (g active).val 0 1 ≠ 0 := by
  let := H.finiteDimensional
  have hHodge (σ : ℂ ≃ₐ[ℚ] ℂ) (u : ℂˣ) : ρ σ u ∈ splitStandardPreimage H b₀ b := by
    have hM := Set.mem_range_self (f := tensorCoordinateMatrix b₀ b ∘ ρ σ) u
    rw [hCoordinates σ] at hM
    obtain ⟨z, hz⟩ := hM
    exact tensor_mem_of_circleCoordinate H b₀ b σ (ρ σ u) z hz
  apply mixedHodgeRow_of_generatedTorus H b₀ b active ρ hρ hHodge
  obtain ⟨σ, z, w, hn⟩ := exists_noncommuting_conjugate_circle H b₀ hNoncomm
  have hM := Set.mem_range_self (f := σ.toRingHom.mapMatrix ∘ circleCoordinateMatrix H b₀) w
  rw [← hCoordinates σ] at hM
  obtain ⟨u, hu⟩ := hM
  refine ⟨σ, u, conjugateCircle_has_offDiagonal H b₀ b active hBasis (ρ σ u) z ?_⟩
  change tensorCoordinateMatrix b₀ b (ρ σ u) = _ at hu
  rw [hu]
  exact hn

#print axioms mixedHodgeRow_of_noncommutativeHodgeGroup

end

end Mumford.HodgeCircle
