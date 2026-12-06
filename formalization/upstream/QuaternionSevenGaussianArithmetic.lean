import MumfordUpstream.QuaternionSevenCubicEmbeddings
import MumfordUpstream.QuaternionSevenTraceGram
import MumfordUpstream.GaussianReferenceNorm
import MumfordUpstream.QuaternionPrimitiveHermitianGramIsometry

/-! The exact rational Hermitian comparison for the conductor-seven
cubic and the actual Gaussian reference curve. -/

namespace Mumford.QuaternionHodgeStructure

open Matrix Module Mumford.Cubic Mumford.CyclicPeriodField
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.ComplexMultiplication.CM

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

private abbrev b := CoverType.gaussian
private abbrev K := PrimitiveDeckField b
private abbrev θ := primitiveDeckImaginary b
private abbrev p := gaussianReferenceBranch
private abbrev hp := gaussianReferenceBranch_injective
private abbrev ζ := positivePrimitiveDeckRoot b
private abbrev hζ := (positivePrimitiveDeckRoot_isPrimitive b).pow_eq_one
private abbrev V := (compactPeriodRationalPrimitiveProjector b p hp ζ hζ).range

variable {F E : Type}
  [Field F] [NumberField F] [Algebra ℚ F] [NumberField.IsTotallyReal F]
  [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [Algebra F E] [IsScalarTower ℚ F E]
  [Algebra K ℂ] [IsScalarTower ℚ K ℂ] [Algebra K E] [IsScalarTower ℚ K E] [FiniteDimensional K E]

/-- For the cubic with generator of polynomial `X³ + X² - 2 X - 1`,
both scales used for the two components of the marked period admit the
same rational comparison with the actual Gaussian reference curve. -/
theorem markedAuxiliaryHermitian_isometry_of_seventh_cubic_with_scale
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ))
    (hLabels : ∀ i x, τ i (algebraMap F E x) = labels i x)
    (m : MarkedPeriod E) (hE : finrank K E = 3)
    (μ : F) (e : Basis (Fin 3) ℚ F) (he : ∀ j, e j = μ ^ j.val)
    (hμ : μ ^ 3 + μ ^ 2 - 2 * μ - 1 = 0)
    (ν : K) (hν : ν = θ ∨ ν = -θ) (t : F) (hScale : t = -1 ∨ t = μ)
    (hξ : m.ξ = algebraMap K E ν * algebraMap F E t)
    (hη : m.η = -(algebraMap F E μ * m.ξ)) :
    ∃ c : ℚ, c ≠ 0 ∧ ∃ g : (E × E) ≃ₗ[K] V, ∀ x y,
      compactPrimitiveHermitian b p hp ζ hζ (g x) (g y) =
        algebraMap ℚ K c * markedAuxiliaryHermitian b m x y := by
  obtain ⟨d,hd,eA,hTrace⟩ :=
    markedAuxiliaryHermitianGram_of_seventh_cubic_with_scale
      τ labels hLabels m hE μ e he hμ ν hν t hScale hξ hη
  let k := algebraMap ℚ K
  let A := markedAuxiliaryHermitianGram b m eA
  let C := k.mapMatrix Mumford.SevenGaussianGram.cubicTraceMatrix
  have hA : A = k d • C := hTrace
  have hθ : θ * θ = -1 := by
    simpa only [pow_two,primitiveDeckImaginarySquare,map_neg,map_one] using primitiveDeckImaginary_sq b
  obtain ⟨v,s,hs,hB,hDiag,hNear,hFar⟩ := exists_gaussianReferencePrimitiveBandedGram
  let B := compactPrimitiveHermitianGram b p hp ζ hζ v
  obtain ⟨D,hD,hDGram⟩ := Mumford.SevenGaussianGram.exists_normalized_interval_congruence
    (k s • B) hB hDiag hNear hFar
  obtain ⟨P,hP,hPGram⟩ := Mumford.SevenGaussianGram.exists_trace_interval_congruence
    θ hθ (primitiveDeckImaginary_conjugation b)
  let U := D * P
  have hU : U.det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hD hP
  have hUC : Uᴴ * (k s • B) * U = C := by
    calc
      _ = Pᴴ * (Dᴴ * (k s • B) * D) * P := by simp only [U,Matrix.conjTranspose_mul,mul_assoc]
      _ = C := by rw [hDGram]; exact hPGram
  let c := s⁻¹ / d
  have hc : c ≠ 0 := div_ne_zero (inv_ne_zero hs) hd
  have hs' : k s ≠ 0 := (map_ne_zero k).mpr hs
  have hd' : k d ≠ 0 := (map_ne_zero k).mpr hd
  have hUGram : Uᴴ * B * U = k c • A := by
    calc
      _ = (k s)⁻¹ • (Uᴴ * (k s • B) * U) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, inv_smul_smul₀ hs']
      _ = (k s)⁻¹ • C := by rw [hUC]
      _ = k c • A := by
        rw [hA,smul_smul]
        congr 1
        dsimp only [c]
        rw [map_div₀,map_inv₀,div_mul_cancel₀ _ hd']
  exact ⟨c,hc,markedAuxiliaryHermitian_isometry_of_gram b m p hp ζ hζ
    ((τ 0).restrictScalars ℚ) eA v c U hU hUGram⟩

/-- The original formulation at scale minus one. -/
theorem markedAuxiliaryHermitian_isometry_of_seventh_cubic
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ))
    (hLabels : ∀ i x, τ i (algebraMap F E x) = labels i x)
    (m : MarkedPeriod E) (hE : finrank K E = 3)
    (μ : F) (e : Basis (Fin 3) ℚ F) (he : ∀ j, e j = μ ^ j.val)
    (hμ : μ ^ 3 + μ ^ 2 - 2 * μ - 1 = 0)
    (hξ : m.ξ = algebraMap K E θ * algebraMap F E (-1))
    (hη : m.η = -(algebraMap F E μ * m.ξ)) :
    ∃ c : ℚ, c ≠ 0 ∧ ∃ g : (E × E) ≃ₗ[K] V, ∀ x y,
      compactPrimitiveHermitian b p hp ζ hζ (g x) (g y) =
        algebraMap ℚ K c * markedAuxiliaryHermitian b m x y :=
  markedAuxiliaryHermitian_isometry_of_seventh_cubic_with_scale
    τ labels hLabels m hE μ e he hμ θ (Or.inl rfl) (-1) (Or.inl rfl) hξ hη

#print axioms markedAuxiliaryHermitian_isometry_of_seventh_cubic_with_scale
#print axioms markedAuxiliaryHermitian_isometry_of_seventh_cubic

end
end Mumford.QuaternionHodgeStructure
