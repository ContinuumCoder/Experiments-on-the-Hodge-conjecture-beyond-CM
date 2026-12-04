import Mumford.ExceptionalComparison
import MumfordUpstream.PairingCycleConstruction

/-! # Rational exceptional directions on the abelian square

Example 4.1 takes the weights of a cubic field element and its square.
The coefficient action is the permutation of the three embeddings. Under
the stated geometric comparison, both weights have actual rational cycle
representatives on the abelian square and give independent classes modulo
the two divisor products.
-/

namespace Mumford.MumfordSquare

noncomputable section

open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.Albanese.Construction.SegreClosed (abelianProduct)
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexMultiplication.ScalarDescent.CM
open Mumford.Contractions Mumford.ExceptionalComparison
open Mumford.GeometricCorrespondences Mumford.PairingCycleConstruction
open scoped TensorProduct

variable (K : Type*) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] [IsGalois ℚ K]

private def matrixExtension : TripleMatrix →ₗ[ℚ] SplitMatrix K where
  toFun := extendCoefficients
  map_add' a b := by
    ext x y
    simp only [extendCoefficients, Matrix.map_apply, Matrix.add_apply, map_add]
  map_smul' a b := by
    ext x y
    simp only [extendCoefficients, Matrix.map_apply, Matrix.smul_apply]
    rw [RingHom.id_apply, smul_eq_mul, Algebra.smul_def, map_mul]

abbrev square (A : AbelianVariety) := (abelianProduct A A).variety

/-- Exact assembly of the two cycles with weights `σ(μ)` and `σ(μ²)`.
The divisor comparison is imposed after projection to the cohomological
component containing the two classes. -/
theorem cubic_weight_cycles_independent_of_crossed_classes
    (F : Type*) [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (hF : Module.finrank ℚ F = 3) (e : Fin 3 ≃ (F →ₐ[ℚ] K))
    (μ : F) (hμ : μ ∉ Set.range (algebraMap ℚ F))
    (A : AbelianVariety)
    (compare : SplitMatrix K →ₗ[K] K ⊗[ℚ] (square A).rationalCohomology 4)
    (hcompare : Function.Injective (compare.comp (projectorSpan K).subtype))
    (hcycle : ∀ b, compare (extendCoefficients (crossedEndomorphism b)) ∈
      coefficientCycleClasses K (square A) 2)
    (hclass : ∀ g i, scalarConjugate ℚ K ((square A).rationalCohomology 4) g
      (compare (extendCoefficients (exceptionalProjector i))) =
        compare (extendCoefficients (exceptionalProjector (embeddingPermutation e g i))))
    (divisors : Submodule ℚ ((square A).rationalCohomology 4))
    (project : (K ⊗[ℚ] (square A).rationalCohomology 4) →ₗ[K] (K ⊗[ℚ] (square A).rationalCohomology 4))
    (hfix : ∀ i, project (compare (extendCoefficients (exceptionalProjector i))) =
      compare (extendCoefficients (exceptionalProjector i)))
    (hdiv : ∀ a ∈ divisors, project ((1 : K) ⊗ₜ[ℚ] a) ∈ Submodule.span K
      {compare (extendCoefficients trivialProjector), compare (extendCoefficients exteriorProjection)}) :
    ∃ z : Fin 2 → RationalDimensionCycle (square A) 2,
      (∀ j, ∑ i, e i (if j = 0 then μ else μ ^ 2) • compare (extendCoefficients (exceptionalProjector i)) =
        (1 : K) ⊗ₜ[ℚ] (square A).rationalCycleClass 2 (z j)) ∧
      LinearIndependent ℚ (fun j => divisors.mkQ ((square A).rationalCycleClass 2 (z j))) := by
  let rationalCompare := (compare.restrictScalars ℚ).comp (matrixExtension K)
  have hweight (a : F) (g : K ≃ₐ[ℚ] K) (i : Fin 3) : g (e i a) = e (embeddingPermutation e g i) a := by
    simp [embeddingPermutation]
  have hz (j : Fin 2) := exceptional_cycle_on_square_of_crossed_classes K A rationalCompare hcycle
    (fun i => e i (if j = 0 then μ else μ ^ 2)) (embeddingPermutation e) (hweight _) hclass
  choose z hz using hz
  refine ⟨z, hz, ?_⟩
  let Dsplit := Submodule.span K
    {compare (extendCoefficients trivialProjector), compare (extendCoefficients exteriorProjection)}
  let compare' := compare.comp (projectorSpan K).subtype
  have hspan : Dsplit ≤ Submodule.span K {compare' trivialBlock, compare' exteriorBlock} := le_rfl
  have hi := cubic_weight_classes_linearlyIndependent_in_quotient hF e e.injective μ hμ
    compare' hcompare Dsplit hspan
  have hval (j : Fin 2) : compare' (weightedBlock (fun i => e i (if j = 0 then μ else μ ^ 2))) =
      (1 : K) ⊗ₜ[ℚ] (square A).rationalCycleClass 2 (z j) := by
    simpa only [Fin.sum_univ_three, weightedBlock, compare', map_add, map_smul,
      LinearMap.comp_apply, Submodule.subtype_apply, exceptionalBlock, rationalCompare, matrixExtension,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.restrictScalars_apply] using hz j
  simp only [hval] at hi
  have hfixZ (j : Fin 2) : project ((1 : K) ⊗ₜ[ℚ] (square A).rationalCycleClass 2 (z j)) =
      (1 : K) ⊗ₜ[ℚ] (square A).rationalCycleClass 2 (z j) := by
    rw [← hz j, map_sum]
    simp only [map_smul]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun w => e i (if j = 0 then μ else μ ^ 2) • w) (hfix i)
  exact rational_directions_independent_of_projected_extension _ divisors Dsplit project hdiv hfixZ hi

/-- The projected divisor comparison with explicit cycle kernels realizing
the crossed contractions. -/
theorem cubic_weight_cycles_independent_of_projected_divisors
    (F : Type*) [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (hF : Module.finrank ℚ F = 3) (e : Fin 3 ≃ (F →ₐ[ℚ] K))
    (μ : F) (hμ : μ ∉ Set.range (algebraMap ℚ F))
    (A B E : AbelianVariety)
    (D : Profile → ∀ j : Fin 5, Fin 2 → K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1)
    (Γ : Profile → Correspondence (sourceVariety B E) (square A) 10 2)
    (kernel : ∀ b, K ⊗[ℚ] RationalDimensionCycle (Γ b).product (Γ b).codimension)
    (compare : SplitMatrix K →ₗ[K] K ⊗[ℚ] (square A).rationalCohomology 4)
    (hcompare : Function.Injective (compare.comp (projectorSpan K).subtype))
    (identifies : ∀ b, (Γ b).actionWithCoefficients K (kernel b) (pairingProductClass K B E b (D b)) =
      compare (extendCoefficients (crossedEndomorphism b)))
    (hclass : ∀ g i, scalarConjugate ℚ K ((square A).rationalCohomology 4) g
      (compare (extendCoefficients (exceptionalProjector i))) =
        compare (extendCoefficients (exceptionalProjector (embeddingPermutation e g i))))
    (divisors : Submodule ℚ ((square A).rationalCohomology 4))
    (project : (K ⊗[ℚ] (square A).rationalCohomology 4) →ₗ[K] (K ⊗[ℚ] (square A).rationalCohomology 4))
    (hfix : ∀ i, project (compare (extendCoefficients (exceptionalProjector i))) =
      compare (extendCoefficients (exceptionalProjector i)))
    (hdiv : ∀ a ∈ divisors, project ((1 : K) ⊗ₜ[ℚ] a) ∈ Submodule.span K
      {compare (extendCoefficients trivialProjector), compare (extendCoefficients exteriorProjection)}) :
    ∃ z : Fin 2 → RationalDimensionCycle (square A) 2,
      (∀ j, ∑ i, e i (if j = 0 then μ else μ ^ 2) • compare (extendCoefficients (exceptionalProjector i)) =
        (1 : K) ⊗ₜ[ℚ] (square A).rationalCycleClass 2 (z j)) ∧
      LinearIndependent ℚ (fun j => divisors.mkQ ((square A).rationalCycleClass 2 (z j))) := by
  refine cubic_weight_cycles_independent_of_crossed_classes K F hF e μ hμ A compare hcompare ?_
    hclass divisors project hfix hdiv
  intro b
  rw [← identifies]
  exact Correspondence.actionWithCoefficients_preserves_cycles K (Γ b) (kernel b) _
    (pairingProductClass_algebraic K B E b (D b))

/-- The assembly when the divisor subspace is already in the chosen component. -/
theorem cubic_weight_cycles_independent_on_square
    (F : Type*) [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (hF : Module.finrank ℚ F = 3) (e : Fin 3 ≃ (F →ₐ[ℚ] K))
    (μ : F) (hμ : μ ∉ Set.range (algebraMap ℚ F))
    (A B E : AbelianVariety)
    (D : Profile → ∀ j : Fin 5, Fin 2 → K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1)
    (Γ : Profile → Correspondence (sourceVariety B E) (square A) 10 2)
    (kernel : ∀ b, K ⊗[ℚ] RationalDimensionCycle (Γ b).product (Γ b).codimension)
    (compare : SplitMatrix K →ₗ[K] K ⊗[ℚ] (square A).rationalCohomology 4)
    (hcompare : Function.Injective (compare.comp (projectorSpan K).subtype))
    (identifies : ∀ b, (Γ b).actionWithCoefficients K (kernel b) (pairingProductClass K B E b (D b)) =
      compare (extendCoefficients (crossedEndomorphism b)))
    (hclass : ∀ g i, scalarConjugate ℚ K ((square A).rationalCohomology 4) g
      (compare (extendCoefficients (exceptionalProjector i))) =
        compare (extendCoefficients (exceptionalProjector (embeddingPermutation e g i))))
    (divisors : Submodule ℚ ((square A).rationalCohomology 4))
    (hdiv : ∀ a ∈ divisors, (1 : K) ⊗ₜ[ℚ] a ∈ Submodule.span K
      {compare (extendCoefficients trivialProjector), compare (extendCoefficients exteriorProjection)}) :
    ∃ z : Fin 2 → RationalDimensionCycle (square A) 2,
      (∀ j, ∑ i, e i (if j = 0 then μ else μ ^ 2) • compare (extendCoefficients (exceptionalProjector i)) =
        (1 : K) ⊗ₜ[ℚ] (square A).rationalCycleClass 2 (z j)) ∧
      LinearIndependent ℚ (fun j => divisors.mkQ ((square A).rationalCycleClass 2 (z j))) :=
  cubic_weight_cycles_independent_of_projected_divisors K F hF e μ hμ A B E D Γ kernel compare hcompare
    identifies hclass divisors LinearMap.id (fun _ => rfl) hdiv

end

#print axioms cubic_weight_cycles_independent_on_square
#print axioms cubic_weight_cycles_independent_of_projected_divisors
#print axioms cubic_weight_cycles_independent_of_crossed_classes

end Mumford.MumfordSquare
