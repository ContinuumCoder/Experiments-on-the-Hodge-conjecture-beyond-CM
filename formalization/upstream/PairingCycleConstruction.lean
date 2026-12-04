import MumfordUpstream.AbelianProducts
import MumfordUpstream.CorrespondenceCombinations
import MumfordUpstream.ExceptionalCycles
import MumfordUpstream.FixedCoefficientTensor

/-! # The ten pairings on the fourfold product of the auxiliary factors

The product and pair selection maps are geometric. A specified choice of
the divisor on each pair of factors gives a codimension-ten cycle class on
the source. Applying the cycle kernel from the split realization gives a
codimension-two class on the target. The comparison identifying these
classes with the crossed contractions remains an explicit hypothesis.
-/

namespace Mumford.PairingCycleConstruction

noncomputable section

open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.Albanese.Construction.SegreClosed (abelianProduct)
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexMultiplication.ScalarDescent.CM
open Mumford.AbelianProducts Mumford.GeometricCorrespondences Mumford.Contractions
open scoped TensorProduct

variable (K : Type*) [Field K] [Algebra ℚ K] (B E : AbelianVariety)

abbrev sourceVariety := (fourAuxiliaryProduct B E).variety

abbrev pairingVariety (j : Fin 5) :=
  (abelianProduct (auxiliaryFactor B E j) (auxiliaryFactor B E j)).variety

/-- There are five factors in each exterior-cube source and two positive
slots, giving ten divisor pairings. -/
def pairingIndex : Fin 10 ≃ Fin 5 × Fin 2 := Fintype.equivOfCardEq (by simp)

def pairingDivisorClass (pattern : Profile)
    (D : ∀ j : Fin 5, Fin 2 → K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1)
    (i : Fin 10) : K ⊗[ℚ] (sourceVariety B E).rationalCohomology 2 :=
  let j := (pairingIndex i).1
  let k := (pairingIndex i).2
  ((evenPullback (pairMap B E pattern j k) 1).baseChange K)
    (((pairingVariety B E j).rationalCycleClass 1).baseChange K (D j k))

theorem pairingDivisorClass_algebraic (pattern : Profile)
    (D : ∀ j : Fin 5, Fin 2 → K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1)
    (i : Fin 10) : pairingDivisorClass K B E pattern D i ∈ coefficientCycleClasses K (sourceVariety B E) 1 := by
  unfold pairingDivisorClass
  exact rational_map_baseChange_preserves_cycles K _ (evenPullback_preserves_algebraic _ 1)
    _ ⟨D (pairingIndex i).1 (pairingIndex i).2, rfl⟩

def pairingProductClass (pattern : Profile)
    (D : ∀ j : Fin 5, Fin 2 → K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1) :
    K ⊗[ℚ] (sourceVariety B E).rationalCohomology 20 :=
  divisorCup K (sourceVariety B E) 10 (pairingDivisorClass K B E pattern D)

theorem pairingProductClass_algebraic (pattern : Profile)
    (D : ∀ j : Fin 5, Fin 2 → K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1) :
    pairingProductClass K B E pattern D ∈ coefficientCycleClasses K (sourceVariety B E) 10 :=
  divisorCup_preserves_cycles K (sourceVariety B E) 10 _ (pairingDivisorClass_algebraic K B E pattern D)

/-- Once the split realization and its polarization comparison are supplied,
apply the actual ten divisor pairings to produce the rational class in
Example 4.1. -/
theorem rational_exceptional_cycle_of_pairing_geometry [FiniteDimensional ℚ K]
    (X : Variety)
    (D : Profile → ∀ j : Fin 5, Fin 2 → K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1)
    (Γ : Profile → Correspondence (sourceVariety B E) X 10 2)
    (comparison : TripleMatrix →ₗ[ℚ] K ⊗[ℚ] X.rationalCohomology 4)
    (identifies : ∀ b, (Γ b).action.baseChange K (pairingProductClass K B E b (D b)) =
      comparison (crossedEndomorphism b))
    (w : Fin 3 → K) (h : X.rationalCohomology 4)
    (rationality : ∑ i, w i • comparison (exceptionalProjector i) = (1 : K) ⊗ₜ[ℚ] h) :
    ∃ z : RationalDimensionCycle X 2, X.rationalCycleClass 2 z = h := by
  have hz (b : Profile) : ∃ z : K ⊗[ℚ] RationalDimensionCycle X 2,
      (X.rationalCycleClass 2).baseChange K z = comparison (crossedEndomorphism b) := by
    have hm := Correspondence.action_baseChange_preserves_cycles K (Γ b) _
      (pairingProductClass_algebraic K B E b (D b))
    rwa [identifies b] at hm
  choose z hZd using hz
  exact Mumford.ExceptionalCycles.rational_cycle_from_crossed_pairings K X comparison z hZd w h rationality

/-- Trace descent of a Galois-equivariant weighted sum of the projector
classes, given cycle classes for the eight actual crossed contractions. -/
theorem exceptional_cycle_on_square_of_crossed_classes [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (A : AbelianVariety)
    (comparison : TripleMatrix →ₗ[ℚ] K ⊗[ℚ] (abelianProduct A A).variety.rationalCohomology 4)
    (hcycle : ∀ b, comparison (crossedEndomorphism b) ∈
      coefficientCycleClasses K (abelianProduct A A).variety 2)
    (w : Fin 3 → K) (perm : (K ≃ₐ[ℚ] K) → Equiv.Perm (Fin 3))
    (hweight : ∀ g i, g (w i) = w (perm g i))
    (hclass : ∀ g i, scalarConjugate ℚ K ((abelianProduct A A).variety.rationalCohomology 4) g
      (comparison (exceptionalProjector i)) = comparison (exceptionalProjector (perm g i))) :
    ∃ z : RationalDimensionCycle (abelianProduct A A).variety 2,
      ∑ i, w i • comparison (exceptionalProjector i) =
        (1 : K) ⊗ₜ[ℚ] (abelianProduct A A).variety.rationalCycleClass 2 z := by
  let X := (abelianProduct A A).variety
  choose z hZd using hcycle
  obtain ⟨h, hh⟩ := Mumford.weighted_coefficient_sum_descends K (X.rationalCohomology 4) (Fin 3)
    w (fun i => comparison (exceptionalProjector i)) perm hweight hclass
  obtain ⟨q, hq⟩ := Mumford.ExceptionalCycles.rational_cycle_from_crossed_pairings K X comparison z hZd w h hh
  exact ⟨q, hq ▸ hh⟩

/-- A crossed comparison realized by explicitly given kernels is one way
to supply the cycle classes for trace descent. -/
theorem exceptional_cycle_on_square [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (A : AbelianVariety)
    (D : Profile → ∀ j : Fin 5, Fin 2 → K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1)
    (Γ : Profile → Correspondence (sourceVariety B E) (abelianProduct A A).variety 10 2)
    (kernel : ∀ b, K ⊗[ℚ] RationalDimensionCycle (Γ b).product (Γ b).codimension)
    (comparison : TripleMatrix →ₗ[ℚ] K ⊗[ℚ] (abelianProduct A A).variety.rationalCohomology 4)
    (identifies : ∀ b, (Γ b).actionWithCoefficients K (kernel b) (pairingProductClass K B E b (D b)) =
      comparison (crossedEndomorphism b))
    (w : Fin 3 → K) (perm : (K ≃ₐ[ℚ] K) → Equiv.Perm (Fin 3))
    (hweight : ∀ g i, g (w i) = w (perm g i))
    (hclass : ∀ g i, scalarConjugate ℚ K ((abelianProduct A A).variety.rationalCohomology 4) g
      (comparison (exceptionalProjector i)) = comparison (exceptionalProjector (perm g i))) :
    ∃ z : RationalDimensionCycle (abelianProduct A A).variety 2,
      ∑ i, w i • comparison (exceptionalProjector i) =
        (1 : K) ⊗ₜ[ℚ] (abelianProduct A A).variety.rationalCycleClass 2 z := by
  refine exceptional_cycle_on_square_of_crossed_classes K A comparison ?_ w perm hweight hclass
  intro b
  rw [← identifies]
  exact Correspondence.actionWithCoefficients_preserves_cycles K (Γ b) (kernel b) _
    (pairingProductClass_algebraic K B E b (D b))

end

#print axioms pairingProductClass_algebraic
#print axioms rational_exceptional_cycle_of_pairing_geometry
#print axioms exceptional_cycle_on_square_of_crossed_classes
#print axioms exceptional_cycle_on_square

end Mumford.PairingCycleConstruction
