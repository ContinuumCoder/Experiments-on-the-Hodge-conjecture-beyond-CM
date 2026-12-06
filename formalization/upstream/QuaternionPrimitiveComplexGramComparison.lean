import MumfordUpstream.CyclicPeriodCompactGramSignature
import MumfordUpstream.QuaternionAuxiliaryGramSignature

/-! The actual auxiliary and primitive compact Hermitian matrices become
congruent at the inverse deck character after a rational orientation sign. -/

namespace Mumford.QuaternionHodgeStructure

open Matrix Module Mumford.Cubic Mumford.CyclicPeriodField
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open scoped Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable (b : CoverType) {E : Type} [Field E] [NumberField E] [Algebra ℚ E]
variable [NumberField.IsCMField E]

private abbrev K := PrimitiveDeckField b

variable [Algebra (K b) E] [IsScalarTower ℚ (K b) E] [FiniteDimensional (K b) E]
variable (m : MarkedPeriod E) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
variable (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

/-- At the inverse deck embedding, the two actual Gram matrices are
complex congruent with the rational orientation dictated by their Hodge
signatures. -/
theorem exists_markedAuxiliary_compact_complexGram_comparison
    (hRoot : IsPrimitiveRoot ζ b.coverDegree) (hE : finrank (K b) E = 3)
    (hOrient : ∀ φ : Emb E, m.orient φ = true ↔
      φ (algebraMap (K b) E (primitiveDeckRoot b)) = ζ⁻¹)
    (e : Basis (Fin 6) (K b) (E × E)) (he : (markedAuxiliaryHermitianGram b m e).det ≠ 0)
    (f : Basis (Fin 6) (K b) (compactPeriodRationalPrimitiveProjector b p hp ζ hζ).range) :
    let A := markedAuxiliaryHermitianGram b m e
    let B := compactPrimitiveHermitianGram b p hp ζ hζ f
    let σ := (primitiveDeckFieldEmbedding b ζ⁻¹ hRoot.inv).toRingHom
    ∃ (c : ℚ), (c = 1 ∨ c = -1) ∧ ∃ P : Matrix (Fin 6) (Fin 6) ℂ, P.det ≠ 0 ∧
      Pᴴ * σ.mapMatrix B * P = σ.mapMatrix (algebraMap ℚ (K b) c • A) := by
  intro A B σ
  let χ := primitiveDeckFieldEmbedding b ζ⁻¹ hRoot.inv
  let : Algebra (K b) ℂ := χ.toRingHom.toAlgebra
  let : IsScalarTower ℚ (K b) ℂ := IsScalarTower.of_algebraMap_eq fun r => (χ.commutes r).symm
  let A₀ := σ.mapMatrix A
  let B₀ := σ.mapMatrix B
  obtain ⟨a,ha,hAh,Apos,Aneg,hAdpos,hAdneg,hPA,hNA⟩ :=
    exists_markedAuxiliaryGram_definite_subspaces b m hE e he ζ⁻¹ hRoot.inv rfl hOrient
  obtain ⟨d,hd,Bpos,Bneg,hBdpos,hBdneg,hPB,hNB⟩ :=
    exists_compactPrimitiveGram_definite_subspaces b p hp ζ hζ hRoot f
  have hA₀d : A₀.det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero _).mpr he
  have hB₀d : B₀.det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero _).mpr (compactPrimitiveHermitianGram_det_ne_zero b p hp ζ hζ f)
  have ha₀ : (a : ℂ) ≠ 0 := by rcases ha with h|h <;> simp [h]
  have hd₀ : (d : ℂ) ≠ 0 := by rcases hd with h|h <;> simp [h]
  have hBh₀ : B.IsHermitian := compactPrimitiveHermitianGram_star b p hp ζ hζ f
  have hB₀h : B₀.IsHermitian := hBh₀.map σ (primitiveDeckFieldEmbedding_star b ζ⁻¹ hRoot.inv)
  have hdSelf : IsSelfAdjoint (d : ℂ) := by
    change star (d : ℂ) = _
    rw [show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast]
    exact Complex.conj_ofReal _
  have hBh : ((d : ℂ) • B₀).IsHermitian := hB₀h.smul hdSelf
  have hAd : ((a : ℂ) • A₀).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ ha₀) hA₀d
  have hBd : ((d : ℂ) • B₀).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hd₀) hB₀d
  have hDimA : Module.finrank ℂ Apos + Module.finrank ℂ Aneg = Fintype.card (Fin 6) := by
    rw [hAdpos,hAdneg,Fintype.card_fin]
  have hDimB : Module.finrank ℂ Bpos + Module.finrank ℂ Bneg = Fintype.card (Fin 6) := by
    rw [hBdpos,hBdneg,Fintype.card_fin]
  obtain ⟨P,hPd,hP⟩ := Mumford.complexHermitian_congruent_of_matching_definite_subspaces
    ((a : ℂ) • A₀) ((d : ℂ) • B₀) hAh hBh hAd hBd Apos Aneg Bpos Bneg hPA hNA hPB hNB
    hDimA hDimB (hAdpos.trans hBdpos.symm)
  let c := d * a
  have hc : c = 1 ∨ c = -1 := by rcases ha with ha|ha <;> rcases hd with hd|hd <;> simp [c,ha,hd]
  have hdd : (d : ℂ) * (d : ℂ) = 1 := by rcases hd with hd|hd <;> simp [hd]
  refine ⟨c,hc,P,hPd,?_⟩
  have hComp : Pᴴ * B₀ * P = (c : ℂ) • A₀ := by
    have hh : (d : ℂ) • (Pᴴ * B₀ * P) = (a : ℂ) • A₀ := by
      simpa only [Matrix.mul_smul,Matrix.smul_mul] using hP
    have h := congrArg ((d : ℂ) • ·) hh
    simpa only [smul_smul,hdd,one_smul,c,Rat.cast_mul] using h
  rw [hComp]
  ext i j
  change (c : ℂ) * σ (A i j) = σ (algebraMap ℚ (K b) c * A i j)
  rw [map_mul]
  exact congrArg (· * σ (A i j)) (χ.commutes c).symm

#print axioms exists_markedAuxiliary_compact_complexGram_comparison

end

end Mumford.QuaternionHodgeStructure
