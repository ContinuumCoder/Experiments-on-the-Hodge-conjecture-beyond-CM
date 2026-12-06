import MumfordUpstream.PrimitiveHermitianDifferenceNorm
import MumfordUpstream.PrimitiveHermitianWittDescent
import MumfordUpstream.QuaternionPrimitiveComplexGramComparison
import MumfordUpstream.QuaternionPrimitiveHermitianGramIsometry

/-! The determinant and archimedean input for splitting the difference
of the quaternionic and compact primitive forms. -/

namespace Mumford.QuaternionHodgeStructure

open Matrix Module Mumford.Cubic Mumford.CyclicPeriodField
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open scoped Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable (b : CoverType) {E : Type} [Field E] [NumberField E] [Algebra ℚ E]
variable [NumberField.IsCMField E]

private abbrev K := PrimitiveDeckField b
private abbrev I := Fin 6 ⊕ Fin 6

variable [Algebra (K b) E] [IsScalarTower ℚ (K b) E] [FiniteDimensional (K b) E]
variable (m : MarkedPeriod E) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

private abbrev V := (compactPeriodRationalPrimitiveProjector b p hp ζ hζ).range

/-- The native difference has an explicit determinant norm and is split
at the complex embedding that realizes the marked period. -/
theorem exists_markedAuxiliary_compact_difference_arithmetic_data
    (hRoot : IsPrimitiveRoot ζ b.coverDegree) (hE : finrank (K b) E = 3)
    (hOrient : ∀ φ : Emb E, m.orient φ = true ↔
      φ (algebraMap (K b) E (primitiveDeckRoot b)) = ζ⁻¹)
    (e : Basis (Fin 6) (K b) (E × E)) (hA : NegativeDeterminantIsNorm b (markedAuxiliaryHermitianGram b m e))
    (f : Basis (Fin 6) (K b) (V b p hp ζ hζ))
    (hB : NegativeDeterminantIsNorm b (compactPrimitiveHermitianGram b p hp ζ hζ f)) :
    let A := markedAuxiliaryHermitianGram b m e
    let B := compactPrimitiveHermitianGram b p hp ζ hζ f
    let σ := (primitiveDeckFieldEmbedding b ζ⁻¹ hRoot.inv).toRingHom
    ∃ c : ℚ, c ≠ 0 ∧ let Ac := algebraMap ℚ (K b) c • A
      let C : Matrix I I (K b) := Matrix.fromBlocks Ac 0 0 (-B)
      C.IsHermitian ∧
      (∃ u : K b, u ≠ 0 ∧ algebraMap ℚ (K b) (Algebra.norm ℚ u) = C.det) ∧
      (∃ T : Matrix I I ℂ, T.det ≠ 0 ∧ Tᴴ * σ.mapMatrix C * T = Matrix.fromBlocks 0 1 1 0) ∧
      ∃ P : Matrix (Fin 6) (Fin 6) ℂ, P.det ≠ 0 ∧ Pᴴ * σ.mapMatrix B * P = σ.mapMatrix Ac := by
  intro A B σ
  have he : A.det ≠ 0 := by
    obtain ⟨u,hu,h⟩ := hA
    have hn : Algebra.norm ℚ u ≠ 0 := (Algebra.norm_ne_zero_iff (R := ℚ)).2 hu
    exact neg_ne_zero.mp (h ▸ (map_ne_zero (algebraMap ℚ (K b))).mpr hn)
  obtain ⟨c,hc,P,hPd,hP⟩ :=
    exists_markedAuxiliary_compact_complexGram_comparison b m p hp ζ hζ hRoot hE hOrient e he f
  have hc₀ : c ≠ 0 := by rcases hc with h|h <;> simp [h]
  let Ac := algebraMap ℚ (K b) c • A
  have hAc : Ac.det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ ((map_ne_zero (algebraMap ℚ (K b))).mpr hc₀)) he
  have hAhc : (σ.mapMatrix Ac).IsHermitian := by
    rw [← hP]
    have hBb : B.IsHermitian := compactPrimitiveHermitianGram_star b p hp ζ hζ f
    exact Matrix.isHermitian_conjTranspose_mul_mul P (hBb.map σ
      (primitiveDeckFieldEmbedding_star b ζ⁻¹ hRoot.inv))
  have hAh : Ac.IsHermitian :=
    (Matrix.isHermitian_map_iff (primitiveDeckFieldEmbedding_star b ζ⁻¹ hRoot.inv) σ.injective).mp hAhc
  have hBb : B.IsHermitian := compactPrimitiveHermitianGram_star b p hp ζ hζ f
  have hC : (Matrix.fromBlocks Ac 0 0 (-B)).IsHermitian := by
    change (Matrix.fromBlocks Ac 0 0 (-B))ᴴ = _
    rw [Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_zero,Matrix.conjTranspose_neg,hAh.eq,hBb.eq]
  have hAcd : (σ.mapMatrix Ac).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero _).mpr hAc
  obtain ⟨T,hTd,hT⟩ := complexHermitian_difference_is_split (σ.mapMatrix Ac) (σ.mapMatrix B) P hAhc hAcd hP
  have hMap : σ.mapMatrix (Matrix.fromBlocks Ac 0 0 (-B)) =
      Matrix.fromBlocks (σ.mapMatrix Ac) 0 0 (-(σ.mapMatrix B)) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> simp
  exact ⟨c,hc₀,hC,primitiveHermitian_difference_det_norm b A B hA hB c hc₀,
    ⟨T,hTd,hMap.symm ▸ hT⟩,P,hPd,hP⟩

/-- The remaining rational arithmetic input is splitting the native
difference from its determinant norm and its archimedean splitting. -/
theorem markedAuxiliaryHermitian_isometry_of_arithmetic_split
    (hRoot : IsPrimitiveRoot ζ b.coverDegree) (hE : finrank (K b) E = 3)
    (φ : E →ₐ[ℚ] ℂ)
    (hOrient : ∀ ψ : Emb E, m.orient ψ = true ↔
      ψ (algebraMap (K b) E (primitiveDeckRoot b)) = ζ⁻¹)
    (e : Basis (Fin 6) (K b) (E × E)) (hA : NegativeDeterminantIsNorm b (markedAuxiliaryHermitianGram b m e))
    (f : Basis (Fin 6) (K b) (V b p hp ζ hζ))
    (hB : NegativeDeterminantIsNorm b (compactPrimitiveHermitianGram b p hp ζ hζ f))
    (split : ∀ C : Matrix I I (K b), C.IsHermitian →
      (∃ u : K b, u ≠ 0 ∧ algebraMap ℚ (K b) (Algebra.norm ℚ u) = C.det) →
      (∃ T : Matrix I I ℂ, T.det ≠ 0 ∧
        Tᴴ * (primitiveDeckFieldEmbedding b ζ⁻¹ hRoot.inv).toRingHom.mapMatrix C * T =
          Matrix.fromBlocks 0 1 1 0) →
      ∃ F : Matrix I I (K b), F.det ≠ 0 ∧ Fᴴ * C * F = Matrix.fromBlocks 0 1 1 0) :
    ∃ (c : ℚ), c ≠ 0 ∧ ∃ g : (E × E) ≃ₗ[K b] (V b p hp ζ hζ), ∀ x y,
      compactPrimitiveHermitian b p hp ζ hζ (g x) (g y) =
        algebraMap ℚ (K b) c * markedAuxiliaryHermitian b m x y := by
  obtain ⟨c,hc,hH,hN,hT,P,_,hP⟩ :=
    exists_markedAuxiliary_compact_difference_arithmetic_data b m p hp ζ hζ hRoot hE hOrient e hA f hB
  obtain ⟨F,hFd,hF⟩ := split _ hH hN hT
  exact ⟨c,hc,markedAuxiliaryHermitian_isometry_of_split_difference b m p hp ζ hζ φ e f ζ⁻¹ hRoot.inv
    c F hFd hF P hP⟩

/-- The concrete quaternionic and compact Hermitian spaces are
isometric up to rational scale, conditional on the standard rational
quadratic-form theorem of Meyer. -/
theorem markedAuxiliaryHermitian_isometry_of_meyer
    (hRoot : IsPrimitiveRoot ζ b.coverDegree) (hE : finrank (K b) E = 3)
    (φ : E →ₐ[ℚ] ℂ)
    (hOrient : ∀ ψ : Emb E, m.orient ψ = true ↔
      ψ (algebraMap (K b) E (primitiveDeckRoot b)) = ζ⁻¹)
    (e : Basis (Fin 6) (K b) (E × E)) (hA : NegativeDeterminantIsNorm b (markedAuxiliaryHermitianGram b m e))
    (f : Basis (Fin 6) (K b) (V b p hp ζ hζ))
    (hB : NegativeDeterminantIsNorm b (compactPrimitiveHermitianGram b p hp ζ hζ f))
    (meyer : ∀ (ι : Type) [Fintype ι] (Q : QuadraticForm ℚ (ι → K b)),
      5 ≤ Module.finrank ℚ (ι → K b) →
      (∃ x, 0 < Q x) → (∃ y, Q y < 0) → ∃ v, v ≠ 0 ∧ Q v = 0) :
    ∃ (c : ℚ), c ≠ 0 ∧ ∃ g : (E × E) ≃ₗ[K b] (V b p hp ζ hζ), ∀ x y,
      compactPrimitiveHermitian b p hp ζ hζ (g x) (g y) =
        algebraMap ℚ (K b) c * markedAuxiliaryHermitian b m x y :=
  markedAuxiliaryHermitian_isometry_of_arithmetic_split b m p hp ζ hζ hRoot hE φ hOrient e hA f hB
    (primitiveHermitian_difference_rationalSplit_of_meyer b ζ⁻¹ hRoot.inv meyer)

#print axioms exists_markedAuxiliary_compact_difference_arithmetic_data
#print axioms markedAuxiliaryHermitian_isometry_of_arithmetic_split
#print axioms markedAuxiliaryHermitian_isometry_of_meyer

end

end Mumford.QuaternionHodgeStructure
