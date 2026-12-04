import Mumford.BalancedInvariants
import MumfordUpstream.CycleTrace
import OAI.AlgebraicGeometry.Betti.GeometricClasses

/-! # From the split tensor calculation to ordinary Hodge classes

For a given variety, the comparison in §4 supplies the lift into copies
of the balanced tensor model, for instance the blocks coming from the
factors of a power. The classes of the individual permutation pairings
have explicit cycle witnesses after extension of coefficients. Invariant
exhaustion, linearity and rational trace then give rational cycles for
all the indicated Hodge classes.
-/

namespace Mumford.TensorHodgeReduction

noncomputable section

open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open Mumford.BalancedInvariants Mumford.SlotInvariants
open scoped TensorProduct

variable (K : Type*) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]

abbrev BalancedForm (p : ℕ) := SplitSquare K (Fin 3) (Fin p)

/-- The ordinary Hodge conjecture for any actual `X` whose Hodge classes
have the stated split tensor and cycle comparisons. The invariant span
is proved in `BalancedInvariants`, and coefficient descent uses actual
Betti cycle classes. No Hodge conjecture assumption is used. -/
theorem ordinary_hodge_of_tensor_comparison
    (X : IntegralProjectiveVariety) (p : ℕ) (I : Type*) [Fintype I] [DecidableEq I]
    (lift : K ⊗[ℚ] X.rationalCohomology (p + p) →ₗ[K] (I → BalancedForm K p))
    (compare : (I → BalancedForm K p) →ₗ[K] K ⊗[ℚ] X.rationalCohomology (p + p))
    (reconstruct : ∀ a, X.IsRationalHodgeClass p a →
      compare (lift ((1 : K) ⊗ₜ[ℚ] a)) = (1 : K) ⊗ₜ[ℚ] a)
    (invariant : ∀ a, X.IsRationalHodgeClass p a → ∀ i : I,
      ∀ M : Fin 3 → Matrix (Fin 2) (Fin 2) K, (∀ l, (M l).det = 1) →
        (tensorPower (I := Fin p) M).transpose * lift ((1 : K) ⊗ₜ[ℚ] a) i *
          tensorPower (I := Fin p) M = lift ((1 : K) ⊗ₜ[ℚ] a) i)
    (generators : ∀ (i : I) (σ : SlotPerm (Fin 3) (Fin p)),
      ∃ z : K ⊗[ℚ] RationalDimensionCycle X p,
        (X.rationalCycleClass p).baseChange K z = compare (Pi.single i (pairingMatrix σ))) :
    ∀ a, X.IsRationalHodgeClass p a → ∃ z : RationalDimensionCycle X p, X.rationalCycleClass p z = a := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  intro a ha
  let A := LinearMap.range ((X.rationalCycleClass p).baseChange K)
  let tensor := lift ((1 : K) ⊗ₜ[ℚ] a)
  have hspan (i : I) : tensor i ∈ Submodule.span K (Set.range pairingMatrix) :=
    (invariant_form_iff_mem_span_pairings _).1 (invariant a ha i)
  have hslot (i : I) : compare (Pi.single i (tensor i)) ∈ A := by
    let f := compare.comp (LinearMap.single K (fun _ : I => BalancedForm K p) i)
    have hle : Submodule.span K (Set.range pairingMatrix) ≤ Submodule.comap f A := by
      apply Submodule.span_le.mpr
      rintro _ ⟨σ, rfl⟩
      exact generators i σ
    exact hle (hspan i)
  have hclass : (1 : K) ⊗ₜ[ℚ] a ∈ A := by
    rw [← reconstruct a ha]
    change compare tensor ∈ A
    have hsum := LinearMap.sum_single_apply (fun _ : I => BalancedForm K p) tensor
    have hadd : (∑ i : I, compare (Pi.single i (tensor i))) ∈ A := A.sum_mem (fun i _ => hslot i)
    simpa only [← map_sum, hsum] using hadd
  obtain ⟨z, hz⟩ := hclass
  exact (X.mem_rationalAlgebraicClasses_iff p a).mp
    (Mumford.rationalCycle_of_cycleAfterCoefficientExtension K X p a z hz)

end

#print axioms ordinary_hodge_of_tensor_comparison

end Mumford.TensorHodgeReduction
