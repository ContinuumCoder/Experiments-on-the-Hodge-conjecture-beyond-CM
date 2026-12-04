import MumfordUpstream.MumfordNoncommutativeTorus
import Mumford.SplitCocharacters

/-! # Propagating the one active factor under a compatible Galois action -/

namespace Mumford.HodgeCircle

open Matrix Module Mumford.PowerTensorCoordinates Mumford.AdjointFactors
open Mumford.RankOneTorusContraction Mumford.SplitCocharacters
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM
open scoped MatrixGroups

noncomputable section

set_option maxHeartbeats 1000000

private abbrev SL₂ := SL(2, ℂ)
private abbrev GaloisCoeff := ℂ ≃ₐ[ℚ] ℂ

private def coordinateMap (σ : GaloisCoeff) : SL₂ →* SL₂ := SpecialLinearGroup.map σ.toRingHom

private theorem coordinateMap_surjective (σ : GaloisCoeff) : Function.Surjective (coordinateMap σ) := by
  intro g
  refine ⟨coordinateMap σ.symm g, ?_⟩
  apply Subtype.ext
  ext i j
  exact σ.apply_symm_apply (g.val i j)

private theorem coordinateMap_diagonal (σ : GaloisCoeff) (z : ℂˣ) :
    coordinateMap σ (diagonalUnit z) = diagonalUnit (Units.mapEquiv σ.toRingEquiv.toMulEquiv z) := by
  apply Subtype.ext
  change σ.toRingHom.mapMatrix (diagonalUnit z).val = _
  simp only [SpecialLinearGroup.diag2_coe']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Units.mapEquiv]

/-- The exact effect of coefficient conjugation on the split standard
group, where `P j` is the matrix in the target factor numbered `j`. -/
def transportSplitTensor (σ : GaloisCoeff) (π : Equiv.Perm (Fin 3)) (P : Fin 3 → SL₂)
    (g : Fin 3 → SL₂) : Fin 3 → SL₂ :=
  fun j => P j * coordinateMap σ (g (π.symm j)) * (P j)⁻¹

private theorem transport_supported (σ : GaloisCoeff) (π : Equiv.Perm (Fin 3)) (P : Fin 3 → SL₂)
    (i : Fin 3) (a : SL₂) :
    transportSplitTensor σ π P (Pi.mulSingle i a) =
      Pi.mulSingle (π i) (P (π i) * coordinateMap σ a * (P (π i))⁻¹) := by
  funext j
  by_cases h : j = π i
  · subst j
    simp [transportSplitTensor]
  · have h' : π.symm j ≠ i := fun hh => h (by rw [← hh, π.apply_symm_apply])
    simp [transportSplitTensor, Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h']

variable {U ι α : Type*} [AddCommGroup U] [Module ℚ U]
  [Fintype ι] [LinearOrder ι] [Fintype α] [DecidableEq α]

private def tensorMat (b₀ : Basis ι ℚ U) (b : Basis (α × FactorWord) ℂ (Complexification U))
    (a : Fin 3 → SL₂) : Matrix ι ι ℂ :=
  endomorphismMatrix (b₀.baseChange ℂ) (tensorStandardRepresentation b a).toLinearMap

private theorem matrix_conjugation_from_intertwine (q a c : SL₂)
    (h : c.val * q.val = q.val * (starRingEnd ℂ).mapMatrix a.val) :
    c = q * coordinateMap (Complex.conjAe.restrictScalars ℚ) a * q⁻¹ := by
  have h' : c * q = q * coordinateMap (Complex.conjAe.restrictScalars ℚ) a := Subtype.ext h
  exact (eq_mul_inv_iff_mul_eq).2 h'

/-- With exact full semilinear tensor coordinates, noncommutativity of
the actual rational Hodge group forces all three split standard factors.
The place permutation must be transitive and real conjugation fixes the
active place. No projection surjectivity or connectedness is assumed. -/
theorem tensorStandard_mem_hodge_of_semilinearContraction [Nonempty α] (H : WeightOneHodgeStructure U)
    (b₀ : Basis ι ℚ U) (b : Basis (α × FactorWord) ℂ (Complexification U)) (active : Fin 3)
    (hBasis : ∀ i x, b (i, x) ∈ H.signSubspace (decide (x active = 0)))
    (π : GaloisCoeff → Equiv.Perm (Fin 3)) (P : GaloisCoeff → Fin 3 → SL₂)
    (hCoord : ∀ σ g, tensorMat b₀ b (transportSplitTensor σ (π σ) (P σ) g) =
      σ.toRingHom.mapMatrix (tensorMat b₀ b g))
    (hReal : π (Complex.conjAe.restrictScalars ℚ) active = active)
    (hTransitive : ∀ i, ∃ σ, π σ active = i)
    (hNoncomm : ¬ ∀ f ∈ rationalAlgebraicHodgeGroup H b₀,
      ∀ g ∈ rationalAlgebraicHodgeGroup H b₀, Commute f g)
    (g : Fin 3 → SL₂) : tensorStandardRepresentation b g ∈ rationalAlgebraicHodgeGroup H b₀ := by
  let := H.finiteDimensional
  let G := splitStandardPreimage H b₀ b
  have hDiag (z : ℂˣ) : tensorStandardRepresentation b (Pi.mulSingle active (diagonalUnit z)) =
      weightOneEquiv H z := tensorStandardRepresentation_active_eq_weightOneEquiv H b active hBasis z
  have hRational (σ : GaloisCoeff) (g : Fin 3 → SL₂) (hg : g ∈ G) :
      transportSplitTensor σ (π σ) (P σ) g ∈ G := by
    change tensorStandardRepresentation b g ∈ rationalAlgebraicHodgeGroup H b₀ at hg
    change tensorStandardRepresentation b (transportSplitTensor σ (π σ) (P σ) g) ∈
      rationalAlgebraicHodgeGroup H b₀
    have he (i j : ι) : tensorMat b₀ b (transportSplitTensor σ (π σ) (P σ) g) i j =
        σ (tensorMat b₀ b g i j) := congrArg (fun A : Matrix ι ι ℂ => A i j) (hCoord σ g)
    exact rationalAlgebraicHodgeGroup_mem_of_galois_matrix H b₀ σ he hg
  let ρ (σ : GaloisCoeff) := supportedTorus (π σ active) (P σ (π σ active))
  have hρ (σ : GaloisCoeff) (z : ℂˣ) :
      tensorMat b₀ b (ρ σ (Units.mapEquiv σ.toRingEquiv.toMulEquiv z)) =
        σ.toRingHom.mapMatrix (endomorphismMatrix (b₀.baseChange ℂ) (weightOneAction H z)) := by
    have hc := hCoord σ (Pi.mulSingle active (diagonalUnit z))
    rw [transport_supported, coordinateMap_diagonal] at hc
    change tensorMat b₀ b (ρ σ (Units.mapEquiv σ.toRingEquiv.toMulEquiv z)) =
      σ.toRingHom.mapMatrix (tensorMat b₀ b (Pi.mulSingle active (diagonalUnit z))) at hc
    unfold tensorMat at hc
    rw [hDiag] at hc
    exact hc
  have hMixed : ∃ a ∈ G, (a active).val 1 0 * (a active).val 1 1 ≠ 0 ∨
      (a active).val 0 0 * (a active).val 0 1 ≠ 0 := by
    refine mixedHodgeRow_of_noncommutativeHodgeGroup H b₀ b active hBasis ρ
      (fun σ => continuous_supportedTorus (π σ active) (P σ (π σ active))) ?_ hNoncomm
    intro σ
    ext M
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨u, rfl⟩ := (Units.mapEquiv σ.toRingEquiv.toMulEquiv).surjective z
      exact ⟨u, (hρ σ u).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨Units.mapEquiv σ.toRingEquiv.toMulEquiv z, hρ σ z⟩
  let σr := Complex.conjAe.restrictScalars ℚ
  let Q := P σr active
  have hFlip (a : SL₂) (ha : Pi.mulSingle active a ∈ G) : Pi.mulSingle active (conjugateAndSwap a) ∈ G := by
    refine activeConjugate_mem_of_semilinearGauge H b₀ b active hBasis Q.val
      (by simp [Q]) ?_ a ha
    intro x y hxy i j
    have hy := matrix_conjugation_from_intertwine Q x y hxy
    have he := hCoord σr (Pi.mulSingle active x)
    rw [transport_supported, hReal] at he
    rw [hy]
    exact congrArg (fun A : Matrix ι ι ℂ => A i j) he
  have hFull := activeSupportedGroup_top_of_mixedHodge H b₀ b active hBasis hFlip hMixed
  change g ∈ G
  apply Subgroup.pi_mem_of_mulSingle_mem g
  intro i
  obtain ⟨σ, hσ⟩ := hTransitive i
  obtain ⟨a, ha⟩ := coordinateMap_surjective σ ((P σ i)⁻¹ * g i * P σ i)
  have hA : Pi.mulSingle active a ∈ G := by
    change a ∈ supportedGroup G active
    rw [hFull]
    exact Subgroup.mem_top a
  have he := hRational σ _ hA
  rw [transport_supported, hσ, ha] at he
  simpa [mul_assoc] using he

#print axioms tensorStandard_mem_hodge_of_semilinearContraction

end

end Mumford.HodgeCircle
