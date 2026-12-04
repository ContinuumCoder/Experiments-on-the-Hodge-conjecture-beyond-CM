import MumfordUpstream.AbelianPowerHodgeGroup
import MumfordUpstream.AbelianPowerHodge
import MumfordUpstream.MumfordSemilinearWords
import Mumford.ComplexEmbeddingTransitivity

/-! # The Hodge conjecture reduction on powers from the original period -/

namespace Mumford.AbelianPowerHodge

open Module OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM ScalarDescent.CM
open Mumford.HodgeCircle Mumford.ExteriorSquare Mumford.PowerTensorCoordinates
open Mumford.AbelianProducts Mumford.AllPowersPairings
open Mumford.BalancedInvariants Mumford.SlotInvariants
open Mumford.GeometricCorrespondences Mumford.PairingCycleConstruction
open Mumford.Contractions (embeddingPermutation)
open Mumford.ComplexEmbeddingTransitivity
open scoped MatrixGroups TensorProduct

noncomputable section

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

private abbrev H1 (A : AbelianVariety) := A.variety.rationalCohomology 1
private abbrev Word := PowerTensorCoordinates.FactorWord
private abbrev SL₂ := SL(2, ℂ)
private abbrev GaloisCoeff := ℂ ≃ₐ[ℚ] ℂ

private theorem factorwise_map_basis {V α : Type*} [AddCommGroup V] [Module ℂ V] [Fintype α] [DecidableEq α]
    (b : Basis (α × Word) ℂ V) (E : V ≃ₗ[ℂ] V) (M : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (v : V) :
    factorwiseAction (b.map E) M (E v) = E (factorwiseAction b M v) := by
  apply (b.map E).repr.injective
  ext ⟨i, w⟩
  rw [factorwiseAction_repr]
  have h (x : V) : (b.map E).repr (E x) = b.repr x := by
    change b.repr (E.symm (E x)) = b.repr x
    rw [LinearEquiv.symm_apply_apply]
  simp only [h, factorwiseAction_repr]

/-- A change of basis by three standard factors conjugates the same tensor action. -/
theorem gauge_tensor_basis {V α : Type*} [AddCommGroup V] [Module ℂ V] [Fintype α] [DecidableEq α]
    (b : Basis (α × Word) ℂ V) (q g : Fin 3 → SL₂) :
    tensorStandardRepresentation (b.map (tensorStandardRepresentation b q)) (q⁻¹ * g * q) =
      tensorStandardRepresentation b g := by
  let f := tensorStandardRepresentation b
  apply LinearEquiv.ext
  intro v
  obtain ⟨x, rfl⟩ := (f q).surjective v
  change factorwiseAction (b.map (f q)) (fun i => ((q⁻¹ * g * q) i).val) (f q x) = f g (f q x)
  rw [factorwise_map_basis]
  change f q (f (q⁻¹ * g * q) x) = f g (f q x)
  have he : f q * f (q⁻¹ * g * q) = f g * f q := by
    rw [← map_mul, ← map_mul]
    simp [mul_assoc]
  exact congrArg (fun E : V ≃ₗ[ℂ] V => E x) he

/-- The three split factors in the actual rational Hodge group on a
single abelian variety, from a cubic-indexed semilinear word comparison. -/
theorem splitStandard_mem_of_cubicWordComparison {U ι α F : Type*} [Field F] [Algebra ℚ F]
    [Algebra.IsAlgebraic ℚ F] [AddCommGroup U] [Module ℚ U] [Fintype ι] [LinearOrder ι]
    [Fintype α] [DecidableEq α] [Nonempty α]
    (H : WeightOneHodgeStructure U) (b₀ : Basis ι ℚ U)
    (b : Basis (α × Word) ℂ (Complexification U)) (active : Fin 3)
    (hTyped : ∀ i w, b (i,w) ∈ H.signSubspace (decide (w active = 0)))
    (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (hReal : ∀ x, (labels active x).im = 0)
    (P : GaloisCoeff → Fin 3 → SL₂) (c : GaloisCoeff → ℂ)
    (hWord : ∀ σ i w, scalarConjugate ℚ ℂ U σ (b (i,w)) =
      c σ • factorwiseAction b (fun l => (P σ l).val)
        (b (i, w ∘ (embeddingPermutation labels σ).symm)))
    (hNoncomm : ¬ ∀ f ∈ rationalAlgebraicHodgeGroup H b₀,
      ∀ g ∈ rationalAlgebraicHodgeGroup H b₀, Commute f g)
    (g : Fin 3 → SL₂) : tensorStandardRepresentation b g ∈ rationalAlgebraicHodgeGroup H b₀ :=
  tensorStandard_mem_hodge_of_semilinearContraction H b₀ b active hTyped
    (embeddingPermutation labels) P
    (fun σ g => splitTensorSemilinearCoordinates b₀ b σ (embeddingPermutation labels σ) (P σ) (c σ) (hWord σ) g)
    (embeddingPermutation_conjugation_of_real labels active hReal)
    (embeddingPermutation_transitive labels active) hNoncomm g

/-- For every positive codimension on an actual positive power, the
geometric pairing identities plus the degree-one cubic period comparison
give a rational cycle representing each rational Hodge class. -/
theorem ordinary_hodge_on_power_of_cubicWordComparison
    {K F ι : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    [Field F] [Algebra ℚ F] [Algebra.IsAlgebraic ℚ F]
    [Fintype ι] [LinearOrder ι] (e : K →ₐ[ℚ] ℂ)
    (A B E : AbelianVariety) (r n : ℕ) [LinearOrder (Fin (r + 1) × ι)]
    (H : HodgeOne A) (J : HodgeOne (abelianPower A r)) (C : CupComparison (abelianPower A r) J)
    (h₁ : H.holomorphic = A.h1Holomorphic) (h₂ : H.antiholomorphic = A.h1Antiholomorphic)
    (j₁ : J.holomorphic = (abelianPower A r).h1Holomorphic) (j₂ : J.antiholomorphic = (abelianPower A r).h1Antiholomorphic)
    (b₀ : Basis ι ℚ (H1 A)) (b : Basis Word K (K ⊗[ℚ] H1 A)) (d : Basis Word ℂ (Complexification (H1 A)))
    (hCoefficients : ∀ w, extendCoefficients e (H1 A) (b w) = d w)
    (q : Fin 3 → SL₂) (active : Fin 3)
    (hTyped : ∀ w, (tensorStandardRepresentation (singleWordBasis d) q) (d w) ∈
      H.signSubspace (decide (w active = 0)))
    (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (hReal : ∀ x, (labels active x).im = 0)
    (P : GaloisCoeff → Fin 3 → SL₂) (c : GaloisCoeff → ℂ)
    (hWord : let t := (singleWordBasis d).map (tensorStandardRepresentation (singleWordBasis d) q)
      ∀ σ w, scalarConjugate ℚ ℂ (H1 A) σ (t (PUnit.unit,w)) =
        c σ • factorwiseAction t (fun l => (P σ l).val)
          (t (PUnit.unit,w ∘ (embeddingPermutation labels σ).symm)))
    (hNoncomm : ¬ ∀ f ∈ rationalAlgebraicHodgeGroup H b₀,
      ∀ g ∈ rationalAlgebraicHodgeGroup H b₀, Commute f g)
    (D : SlotFactors (Fin (r + 1)) (n + 1) → SlotPerm (Fin 3) (Fin (n + 1)) →
      ∀ j : Fin 5, Fin (n + 1) → K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1)
    (Γ : SlotFactors (Fin (r + 1)) (n + 1) → SlotPerm (Fin 3) (Fin (n + 1)) →
      Correspondence (pairingSource B E n).variety (powerVariety A r) (5 * (n + 1)) (n + 1))
    (kernel : ∀ i σ, K ⊗[ℚ] RationalDimensionCycle (Γ i σ).product (Γ i σ).codimension)
    (identifies : ∀ i σ, (Γ i σ).actionWithCoefficients K (kernel i σ)
      (pairingClass K B E n σ (D i σ)) =
        returnToBetti C (n + 1) r (powerRationalH1Basis A r b₀) (powerH1Basis A r b)
          (Pi.single i (pairingMatrix σ))) :
    ∀ a, (powerVariety A r).IsRationalHodgeClass (n + 1) a →
      ∃ z : RationalDimensionCycle (powerVariety A r) (n + 1),
        (powerVariety A r).rationalCycleClass (n + 1) z = a := by
  apply ordinary_hodge_on_power_of_algebraic_hodge_group K e A B E r n C (powerRationalH1Basis A r b₀)
    (powerH1Basis A r b) _ D Γ kernel identifies
  intro M hM
  let g (i : Fin 3) : SL₂ := ⟨e.toRingHom.mapMatrix (M i), by
    rw [← RingHom.map_det, hM i, map_one]⟩
  let T := tensorStandardRepresentation (singleWordBasis d) g
  refine ⟨powerDiagonal A r T, powerDiagonal_extend_split_action e A r b d hCoefficients M g (fun _ => rfl), ?_⟩
  apply powerDiagonal_mem_hodge_group A r H J h₁ h₂ j₁ j₂ b₀
  change tensorStandardRepresentation (singleWordBasis d) g ∈ rationalAlgebraicHodgeGroup H b₀
  rw [← gauge_tensor_basis (singleWordBasis d) q g]
  exact splitStandard_mem_of_cubicWordComparison H b₀
    ((singleWordBasis d).map (tensorStandardRepresentation (singleWordBasis d) q)) active
    (fun _ w => by simpa using hTyped w) labels hReal P c
    (fun σ i w => by have hi : i = PUnit.unit := Subsingleton.elim _ _; subst i; exact hWord σ w)
    hNoncomm (q⁻¹ * g * q)

#print axioms splitStandard_mem_of_cubicWordComparison
#print axioms ordinary_hodge_on_power_of_cubicWordComparison

end

end Mumford.AbelianPowerHodge
