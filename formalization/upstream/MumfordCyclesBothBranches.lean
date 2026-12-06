import MumfordUpstream.MumfordCMBranch
import MumfordUpstream.CMProductBridge
import MumfordUpstream.CubicFactorSemilinearity

/-! # Rational Hodge cycles from the two branches of the cubic period -/

namespace Mumford.AbelianPowerHodge

open Module OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM ScalarDescent.CM
open Mumford.HodgeCircle Mumford.ExteriorSquare Mumford.PowerTensorCoordinates Mumford.CMHodgeProduct
open Mumford.AbelianProducts Mumford.AllPowersPairings
open Mumford.BalancedInvariants Mumford.SlotInvariants
open Mumford.GeometricCorrespondences Mumford.PairingCycleConstruction
open Mumford.Contractions (embeddingPermutation)
open scoped MatrixGroups TensorProduct

noncomputable section

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

private abbrev H1 (A : AbelianVariety) := A.variety.rationalCohomology 1
private abbrev Word := PowerTensorCoordinates.FactorWord
private abbrev SL₂ := SL(2, ℂ)
private abbrev GalC := ℂ ≃ₐ[ℚ] ℂ

private theorem singleWordBasis_map {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Basis Word ℂ V) (E : V ≃ₗ[ℂ] V) : singleWordBasis (b.map E) = (singleWordBasis b).map E := by
  ext i
  simp

/-- Every rational Hodge class on every positive power is represented by
an actual rational cycle, under the precise original-period comparison
and the geometric pairing correspondences of the manuscript. Commuting
periods use the pinned CM theorem. The other periods use the independent
split contractions. -/
theorem cycles_on_power_of_cubic_comparison
    {K F : Type*} {ι : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    [Field F] [Algebra ℚ F] [Algebra.IsAlgebraic ℚ F]
    [Fintype ι] [LinearOrder ι] (e : K →ₐ[ℚ] ℂ)
    (A B E : AbelianVariety) (r : ℕ) [LinearOrder (Fin (r + 1) × ι)]
    (H : HodgeOne A) (J : HodgeOne (abelianPower A r)) (C : CupComparison (abelianPower A r) J)
    (h₁ : H.holomorphic = A.h1Holomorphic) (h₂ : H.antiholomorphic = A.h1Antiholomorphic)
    (j₁ : J.holomorphic = (abelianPower A r).h1Holomorphic) (j₂ : J.antiholomorphic = (abelianPower A r).h1Antiholomorphic)
    (P₀ : CM.Polarization.WeightOnePolarization H)
    (b₀ : Basis ι ℚ (H1 A)) (b : Basis Word K (K ⊗[ℚ] H1 A)) (d : Basis Word ℂ (Complexification (H1 A)))
    (hCoefficients : ∀ w, extendCoefficients e (H1 A) (b w) = d w)
    (q : Fin 3 → SL₂) (active : Fin 3)
    (hTyped : ∀ w, (tensorStandardRepresentation (singleWordBasis d) q) (d w) ∈
      H.signSubspace (decide (w active = 0)))
    (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (hReal : ∀ x, (labels active x).im = 0)
    (P : GalC → Fin 3 → SL₂) (c : GalC → ℂ)
    (hWord : let t := d.map (tensorStandardRepresentation (singleWordBasis d) q)
      ∀ σ w, scalarConjugate ℚ ℂ (H1 A) σ (t w) =
        c σ • factorwiseAction (singleWordBasis t) (fun l => (P σ l).val)
          (t (w ∘ (embeddingPermutation labels σ).symm)))
    (D : ∀ n, SlotFactors (Fin (r + 1)) (n + 1) → SlotPerm (Fin 3) (Fin (n + 1)) →
      ∀ j : Fin 5, Fin (n + 1) → K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1)
    (Γ : ∀ n, SlotFactors (Fin (r + 1)) (n + 1) → SlotPerm (Fin 3) (Fin (n + 1)) →
      Correspondence (pairingSource B E n).variety (powerVariety A r) (5 * (n + 1)) (n + 1))
    (kernel : ∀ n i σ, K ⊗[ℚ] RationalDimensionCycle (Γ n i σ).product (Γ n i σ).codimension)
    (identifies : ∀ n i σ, (Γ n i σ).actionWithCoefficients K (kernel n i σ)
      (pairingClass K B E n σ (D n i σ)) =
        returnToBetti C (n + 1) r (powerRationalH1Basis A r b₀) (powerH1Basis A r b)
          (Pi.single i (pairingMatrix σ)))
    (p : ℕ) (a : (powerVariety A r).rationalCohomology (p + p))
    (ha : (powerVariety A r).IsRationalHodgeClass p a) :
    ∃ z : RationalDimensionCycle (powerVariety A r) p, (powerVariety A r).rationalCycleClass p z = a := by
  let T := tensorStandardRepresentation (singleWordBasis d) q
  let t := d.map T
  by_cases hc : ∀ f ∈ rationalAlgebraicHodgeGroup H b₀,
    ∀ g ∈ rationalAlgebraicHodgeGroup H b₀, Commute f g
  · obtain ⟨M⟩ := cmProduct_of_commutative_cubic H b₀ P₀ t active
      (fun w => by simpa [t, T] using hTyped w) labels P c hWord hc
    exact power_cycles_of_model A r H J h₁ j₁ j₂ M p a ha
  · cases p with
    | zero => exact degree_zero_cycle (abelianPower A r) C (powerRationalH1Basis A r b₀) a
    | succ n =>
      apply ordinary_hodge_on_power_of_cubicWordComparison e A B E r n H J C h₁ h₂ j₁ j₂ b₀ b d hCoefficients
        q active hTyped labels hReal P c _ hc (D n) (Γ n) (kernel n) (identifies n) a ha
      dsimp only
      intro σ w
      have hw := hWord σ w
      change scalarConjugate ℚ ℂ (H1 A) σ (t w) = _ at hw
      rw [show singleWordBasis t = (singleWordBasis d).map T from singleWordBasis_map d T] at hw
      simpa [t, T] using hw

#print axioms cycles_on_power_of_cubic_comparison

/-- The word-basis comparison in the cycle theorem follows from the comparison
of the three underlying split matrix factors under rational scalar conjugation.
The active Hodge types and Betti classes of the geometric correspondences are
the same inputs as in `cycles_on_power_of_cubic_comparison`. -/
theorem cycles_on_power_of_cubic_factor_transport
    {K F : Type*} {ι : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    [Field F] [Algebra ℚ F] [Algebra.IsAlgebraic ℚ F]
    [Fintype ι] [LinearOrder ι] (e : K →ₐ[ℚ] ℂ)
    (A B E : AbelianVariety) (r : ℕ) [LinearOrder (Fin (r + 1) × ι)]
    (H : HodgeOne A) (J : HodgeOne (abelianPower A r)) (C : CupComparison (abelianPower A r) J)
    (h₁ : H.holomorphic = A.h1Holomorphic) (h₂ : H.antiholomorphic = A.h1Antiholomorphic)
    (j₁ : J.holomorphic = (abelianPower A r).h1Holomorphic) (j₂ : J.antiholomorphic = (abelianPower A r).h1Antiholomorphic)
    (P₀ : CM.Polarization.WeightOnePolarization H)
    (b₀ : Basis ι ℚ (H1 A)) (b : Basis Word K (K ⊗[ℚ] H1 A)) (d : Basis Word ℂ (Complexification (H1 A)))
    (hCoefficients : ∀ w, extendCoefficients e (H1 A) (b w) = d w)
    (q : Fin 3 → SL₂) (active : Fin 3)
    (hTyped : ∀ w, (tensorStandardRepresentation (singleWordBasis d) q) (d w) ∈
      H.signSubspace (decide (w active = 0)))
    (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (hReal : ∀ x, (labels active x).im = 0)
    (φ : GalC → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ ≃+* Matrix (Fin 2) (Fin 2) ℂ)
    (hScalar : ∀ σ l (a : ℂ), φ σ l (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) a) =
      algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) (σ a))
    (hFactors : let t := singleWordBasis d
      ∀ σ l (M : Matrix (Fin 2) (Fin 2) ℂ) v,
        scalarConjugate ℚ ℂ (H1 A) σ (factorwiseAction t (oneFactorMatrix l M) v) =
          factorwiseAction t (oneFactorMatrix (embeddingPermutation labels σ l)
            (φ σ (embeddingPermutation labels σ l) M)) (scalarConjugate ℚ ℂ (H1 A) σ v))
    (D : ∀ n, SlotFactors (Fin (r + 1)) (n + 1) → SlotPerm (Fin 3) (Fin (n + 1)) →
      ∀ j : Fin 5, Fin (n + 1) → K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1)
    (Γ : ∀ n, SlotFactors (Fin (r + 1)) (n + 1) → SlotPerm (Fin 3) (Fin (n + 1)) →
      Correspondence (pairingSource B E n).variety (powerVariety A r) (5 * (n + 1)) (n + 1))
    (kernel : ∀ n i σ, K ⊗[ℚ] RationalDimensionCycle (Γ n i σ).product (Γ n i σ).codimension)
    (identifies : ∀ n i σ, (Γ n i σ).actionWithCoefficients K (kernel n i σ)
      (pairingClass K B E n σ (D n i σ)) =
        returnToBetti C (n + 1) r (powerRationalH1Basis A r b₀) (powerH1Basis A r b)
          (Pi.single i (pairingMatrix σ)))
    (p : ℕ) (a : (powerVariety A r).rationalCohomology (p + p))
    (ha : (powerVariety A r).IsRationalHodgeClass p a) :
    ∃ z : RationalDimensionCycle (powerVariety A r) p, (powerVariety A r).rationalCycleClass p z = a := by
  choose P c hc hWord using fun σ => exists_word_comparison_of_factor_transport d σ
    (embeddingPermutation labels σ) (φ σ) (hScalar σ)
    (factorwise_transport_of_individual_factors d σ (embeddingPermutation labels σ) (φ σ) (hFactors σ))
  let R (σ : GalC) := q⁻¹ * transportSplitTensor σ (embeddingPermutation labels σ) (P σ) q * P σ
  exact cycles_on_power_of_cubic_comparison e A B E r H J C h₁ h₂ j₁ j₂ P₀ b₀ b d hCoefficients
    q active hTyped labels hReal R c
    (fun σ => word_comparison_after_standard_gauge d σ (embeddingPermutation labels σ) (P σ) q (c σ) (hWord σ))
    D Γ kernel identifies p a ha

#print axioms cycles_on_power_of_cubic_factor_transport

end

end Mumford.AbelianPowerHodge
