import MumfordUpstream.PairingCycleConstruction
import MumfordUpstream.TensorHodgeReduction

/-! # Pairing cycles in arbitrary positive degree

The two groups of `q` arguments in §4 give a product of `2q` copies of
the source of the normalized exterior power. Each independent matching
is realized by a map to a square of the corresponding abelian factor.
Pushing the product of the `5q` divisor classes along the comparison
kernel realizes the corresponding invariant in the Betti comparison.
-/

namespace Mumford.AllPowersPairings

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.Albanese.Construction.SegreClosed (abelianProduct)
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open Mumford.AbelianProducts Mumford.BalancedInvariants Mumford.SlotInvariants
open Mumford.GeometricCorrespondences Mumford.PairingCycleConstruction Mumford.TensorHodgeReduction
open scoped TensorProduct

variable (K : Type*) [Field K] [Algebra ℚ K] (B E : AbelianVariety)

def halfProduct (n : ℕ) : AbelianVariety := finiteProduct n fun _ => auxiliaryProduct B E

def pairingSource (n : ℕ) : AbelianVariety := abelianProduct (halfProduct B E n) (halfProduct B E n)

def secondIndex {n : ℕ} (σ : SlotPerm (Fin 3) (Fin (n + 1))) (j : Fin 5) (k : Fin (n + 1)) : Fin (n + 1) :=
  if h : (j : ℕ) < 3 then σ ⟨j, h⟩ k else k

/-- The map selecting the two factors for the `k`-th pairing at the `j`-th
label. On elliptic factors the matching is the identity. -/
def selectedPair (n : ℕ) (σ : SlotPerm (Fin 3) (Fin (n + 1))) (j : Fin 5) (k : Fin (n + 1)) :
    (pairingSource B E n).toOver ⟶ (abelianProduct (auxiliaryFactor B E j) (auxiliaryFactor B E j)).toOver :=
  let factor (s : Fin (n + 1)) := factorProjection n (fun _ => auxiliaryProduct B E) s ≫
    factorProjection 4 (auxiliaryFactor B E) j
  lift (fst _ _ ≫ factor k) (snd _ _ ≫ factor (secondIndex σ j k))

def pairingIndices (n : ℕ) : Fin (5 * (n + 1)) ≃ Fin 5 × Fin (n + 1) := Fintype.equivOfCardEq (by simp)

def pairingClass (n : ℕ) (σ : SlotPerm (Fin 3) (Fin (n + 1)))
    (D : ∀ j : Fin 5, Fin (n + 1) → K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1) :
    K ⊗[ℚ] (pairingSource B E n).variety.rationalCohomology ((5 * (n + 1)) + 5 * (n + 1)) :=
  divisorCup K (pairingSource B E n).variety (5 * (n + 1)) fun i =>
    let (j, k) := pairingIndices n i
    (evenPullback (selectedPair B E n σ j k) 1).baseChange K
      (((pairingVariety B E j).rationalCycleClass 1).baseChange K (D j k))

theorem pairingClass_algebraic (n : ℕ) (σ : SlotPerm (Fin 3) (Fin (n + 1)))
    (D : ∀ j : Fin 5, Fin (n + 1) → K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1) :
    pairingClass K B E n σ D ∈ coefficientCycleClasses K (pairingSource B E n).variety (5 * (n + 1)) := by
  apply divisorCup_preserves_cycles
  intro i
  rcases pairingIndices n i with ⟨j, k⟩
  exact rational_map_baseChange_preserves_cycles K _ (evenPullback_preserves_algebraic _ 1)
    _ ⟨D j k, rfl⟩

abbrev powerVariety (A : AbelianVariety) (r : ℕ) := (finiteProduct r fun _ => A).variety

abbrev powerCohomology (A : AbelianVariety) (r n : ℕ) :=
  K ⊗[ℚ] (powerVariety A r).rationalCohomology ((n + 1) + (n + 1))

/-- The conclusion is stated for the Betti Hodge classes and algebraic
cycles of the actual power `A^(r+1)`. The lift and comparison express
the remaining realization and Hodge group inputs of §3–4. -/
theorem ordinary_hodge_on_power_in_positive_degree [FiniteDimensional ℚ K]
    (A : AbelianVariety) (r n : ℕ) (I : Type*) [Fintype I] [DecidableEq I]
    (liftClass : powerCohomology K A r n →ₗ[K] (I → BalancedForm K (n + 1)))
    (compare : (I → BalancedForm K (n + 1)) →ₗ[K] powerCohomology K A r n)
    (reconstruct : ∀ a, (powerVariety A r).IsRationalHodgeClass (n + 1) a →
      compare (liftClass ((1 : K) ⊗ₜ[ℚ] a)) = (1 : K) ⊗ₜ[ℚ] a)
    (invariant : ∀ a, (powerVariety A r).IsRationalHodgeClass (n + 1) a → ∀ i : I,
      ∀ M : Fin 3 → Matrix (Fin 2) (Fin 2) K, (∀ l, (M l).det = 1) →
        (tensorPower (I := Fin (n + 1)) M).transpose * liftClass ((1 : K) ⊗ₜ[ℚ] a) i *
          tensorPower (I := Fin (n + 1)) M = liftClass ((1 : K) ⊗ₜ[ℚ] a) i)
    (D : I → SlotPerm (Fin 3) (Fin (n + 1)) →
      ∀ j : Fin 5, Fin (n + 1) → K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1)
    (Γ : I → SlotPerm (Fin 3) (Fin (n + 1)) →
      Correspondence (pairingSource B E n).variety (powerVariety A r) (5 * (n + 1)) (n + 1))
    (kernel : ∀ i σ, K ⊗[ℚ] RationalDimensionCycle (Γ i σ).product (Γ i σ).codimension)
    (identifies : ∀ i σ, (Γ i σ).actionWithCoefficients K (kernel i σ)
      (pairingClass K B E n σ (D i σ)) = compare (Pi.single i (pairingMatrix σ))) :
    ∀ a, (powerVariety A r).IsRationalHodgeClass (n + 1) a →
      ∃ z : RationalDimensionCycle (powerVariety A r) (n + 1),
        (powerVariety A r).rationalCycleClass (n + 1) z = a := by
  apply ordinary_hodge_of_tensor_comparison K (powerVariety A r) (n + 1) I liftClass compare reconstruct invariant
  intro i σ
  have h := Correspondence.actionWithCoefficients_preserves_cycles K (Γ i σ) (kernel i σ) _
    (pairingClass_algebraic K B E n σ (D i σ))
  rwa [identifies i σ] at h

end

#print axioms pairingClass_algebraic
#print axioms ordinary_hodge_on_power_in_positive_degree

end Mumford.AllPowersPairings
