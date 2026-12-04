import Mumford.Contractions

/-!
# Transport of the two exceptional directions in Example 4.1

The comparison is required only on the span of the four block projectors.
The left and right Künneth spaces and the divisor products are geometric
inputs. The conclusion transports the arithmetic independence of the
cubic weights to their quotient by the divisor products.
-/

namespace Mumford.ExceptionalComparison

open Mumford.Contractions
open scoped TensorProduct

abbrev SplitMatrix (K : Type*) := Matrix TripleIndex TripleIndex K

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The trivial projector and the three projectors alternating at one label. -/
def projectorSpan (K : Type*) [Field K] [Algebra ℚ K] : Submodule K (SplitMatrix K) :=
  Submodule.span K (insert (extendCoefficients trivialProjector)
    (Set.range fun i => (extendCoefficients (exceptionalProjector i) : SplitMatrix K)))

def trivialBlock : projectorSpan K :=
  ⟨extendCoefficients trivialProjector, Submodule.subset_span (Set.mem_insert _ _)⟩

def exceptionalBlock (i : Fin 3) : projectorSpan K :=
  ⟨extendCoefficients (exceptionalProjector i), Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)⟩

private theorem extended_exterior_decomposition :
    (extendCoefficients exteriorProjection : SplitMatrix K) =
      extendCoefficients trivialProjector + extendCoefficients (exceptionalProjector 0) +
        extendCoefficients (exceptionalProjector 1) + extendCoefficients (exceptionalProjector 2) := by
  apply Matrix.ext
  intro x y
  have h := congrArg (fun A : TripleMatrix => algebraMap ℚ K (A x y)) exterior_projection_decomposition
  simpa only [extendCoefficients, Matrix.map_apply, Matrix.add_apply, map_add] using h

/-- The identity on the exterior square in the tensor-square coordinates. -/
def exteriorBlock : projectorSpan K :=
  ⟨extendCoefficients exteriorProjection, by
    rw [extended_exterior_decomposition]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ trivialBlock.property (exceptionalBlock 0).property)
      (exceptionalBlock 1).property) (exceptionalBlock 2).property⟩

def weightedBlock (w : Fin 3 → K) : projectorSpan K :=
  w 0 • exceptionalBlock 0 + w 1 • exceptionalBlock 1 + w 2 • exceptionalBlock 2

/-- The divisor products have dimension two when the two geometric
generators compare to the trivial projector and the exterior identity. -/
theorem finrank_divisor_products_of_exact_span {H : Type*} [AddCommGroup H] [Module K H]
    (compare : projectorSpan K →ₗ[K] H) (hcompare : Function.Injective compare)
    (divisorProducts : Submodule K H)
    (hdiv : divisorProducts = Submodule.span K {compare trivialBlock, compare exteriorBlock}) :
    Module.finrank K divisorProducts = 2 := by
  let v : Fin 2 → H := ![compare trivialBlock, compare exteriorBlock]
  have hLI : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro a hsum
    have hzero : (a 0 • trivialBlock + a 1 • exteriorBlock : projectorSpan K) = 0 := by
      apply hcompare
      simpa [v, Fin.sum_univ_two] using hsum
    have hmatrix := congrArg (fun T : projectorSpan K => (T : SplitMatrix K)) hzero
    have hcoeff := divisor_projectors_relation (a 0) (a 1) hmatrix
    intro i
    fin_cases i
    · exact hcoeff.1
    · exact hcoeff.2
  have hrange : Set.range v = {compare trivialBlock, compare exteriorBlock} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [v]
    · intro hx
      rcases (Set.mem_insert_iff.mp hx) with rfl | hx
      · exact ⟨0, rfl⟩
      · rw [Set.mem_singleton_iff] at hx
        subst x
        exact ⟨1, rfl⟩
  rw [hdiv, ← hrange, finrank_span_eq_card hLI, Fintype.card_fin]

/-- Linear independence survives a faithful comparison on the projector span
provided the divisor products lie in the span of the two indicated images. -/
theorem cubic_weight_classes_linearlyIndependent_in_quotient {F H : Type*}
    [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F] [AddCommGroup H] [Module K H]
    (hdeg : Module.finrank ℚ F = 3) (σ : Fin 3 → F →ₐ[ℚ] K) (hσ : Function.Injective σ)
    (μ : F) (hμ : μ ∉ Set.range (algebraMap ℚ F))
    (compare : projectorSpan K →ₗ[K] H) (hcompare : Function.Injective compare)
    (divisorProducts : Submodule K H)
    (hdiv : divisorProducts ≤ Submodule.span K {compare trivialBlock, compare exteriorBlock}) :
    LinearIndependent K (fun j : Fin 2 => divisorProducts.mkQ
      (compare (weightedBlock (fun i => σ i (if j = 0 then μ else μ ^ 2))))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha
  let M₀ := weightedBlock (fun i => σ i μ)
  let M₁ := weightedBlock (fun i => σ i (μ ^ 2))
  have hzero : divisorProducts.mkQ (a 0 • compare M₀ + a 1 • compare M₁) = 0 := by
    simpa [Fin.sum_univ_two, M₀, M₁] using ha
  have hmember : a 0 • compare M₀ + a 1 • compare M₁ ∈ divisorProducts :=
    (Submodule.Quotient.mk_eq_zero (p := divisorProducts)).mp hzero
  have hmem := hdiv hmember
  rw [Submodule.mem_span_pair] at hmem
  obtain ⟨c, d, hcd⟩ := hmem
  have hs : a 0 • M₀ + a 1 • M₁ = c • trivialBlock + d • exteriorBlock := by
    apply hcompare
    simpa only [map_add, map_smul] using hcd.symm
  have hsplit := congrArg (fun T : projectorSpan K => (T : SplitMatrix K)) hs
  have hcontraction :
      splitWeightedExceptional (fun i => a 0 * σ i μ + a 1 * σ i (μ ^ 2)) =
        c • extendCoefficients trivialProjector + d • extendCoefficients exteriorProjection := by
    calc
      _ = (↑(a 0 • M₀ + a 1 • M₁) : SplitMatrix K) := by
        apply Matrix.ext
        intro x y
        change splitWeightedExceptional _ x y =
          (a 0 • splitWeightedExceptional (fun i => σ i μ) +
            a 1 • splitWeightedExceptional (fun i => σ i (μ ^ 2))) x y
        simp only [splitWeightedExceptional, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      _ = _ := hsplit
  have hcoeff := cubic_embedding_weights_independent hdeg σ hσ μ hμ (a 0) (a 1) c d hcontraction
  intro j
  fin_cases j
  · exact hcoeff.1
  · exact hcoeff.2

/-- Independence modulo divisor products over the splitting field implies the
same independence for the underlying rational classes. The scalar extension
must send the rational divisor subspace into the chosen extended divisor
subspace. -/
theorem rational_directions_independent_of_extension {H ι : Type*}
    [AddCommGroup H] [Module ℚ H] (classes : ι → H)
    (divisors : Submodule ℚ H) (splitDivisors : Submodule K (K ⊗[ℚ] H))
    (hdivisors : ∀ x ∈ divisors, (1 : K) ⊗ₜ[ℚ] x ∈ splitDivisors)
    (hindependent : LinearIndependent K (fun i => splitDivisors.mkQ ((1 : K) ⊗ₜ[ℚ] classes i))) :
    LinearIndependent ℚ (fun i => divisors.mkQ (classes i)) := by
  let j : H →ₗ[ℚ] (K ⊗[ℚ] H) ⧸ splitDivisors :=
    (splitDivisors.mkQ.restrictScalars ℚ).comp (TensorProduct.mk ℚ K H 1)
  have hker : divisors ≤ LinearMap.ker j := by
    intro x hx
    change splitDivisors.mkQ ((1 : K) ⊗ₜ[ℚ] x) = 0
    exact (Submodule.Quotient.mk_eq_zero (p := splitDivisors)).mpr (hdivisors x hx)
  let jQ := divisors.liftQ j hker
  apply LinearIndependent.of_comp jQ
  simpa [jQ, j, Function.comp_def] using hindependent.restrict_scalars' ℚ

/-- Independence can be detected after applying a projection that fixes the
classes and puts the larger divisor space in the comparison subspace. -/
theorem rational_directions_independent_of_projected_extension {H ι : Type*}
    [AddCommGroup H] [Module ℚ H] (classes : ι → H)
    (divisors : Submodule ℚ H) (splitDivisors : Submodule K (K ⊗[ℚ] H))
    (project : (K ⊗[ℚ] H) →ₗ[K] (K ⊗[ℚ] H))
    (hdivisors : ∀ x ∈ divisors, project ((1 : K) ⊗ₜ[ℚ] x) ∈ splitDivisors)
    (hfix : ∀ i, project ((1 : K) ⊗ₜ[ℚ] classes i) = (1 : K) ⊗ₜ[ℚ] classes i)
    (hindependent : LinearIndependent K (fun i => splitDivisors.mkQ ((1 : K) ⊗ₜ[ℚ] classes i))) :
    LinearIndependent ℚ (fun i => divisors.mkQ (classes i)) := by
  let j : H →ₗ[ℚ] (K ⊗[ℚ] H) ⧸ splitDivisors :=
    (splitDivisors.mkQ.restrictScalars ℚ).comp
      ((project.restrictScalars ℚ).comp (TensorProduct.mk ℚ K H 1))
  have hker : divisors ≤ LinearMap.ker j := by
    intro x hx
    change splitDivisors.mkQ (project ((1 : K) ⊗ₜ[ℚ] x)) = 0
    exact (Submodule.Quotient.mk_eq_zero (p := splitDivisors)).mpr (hdivisors x hx)
  let jQ := divisors.liftQ j hker
  apply LinearIndependent.of_comp jQ
  simpa [jQ, j, Function.comp_def, hfix] using hindependent.restrict_scalars' ℚ

end Mumford.ExceptionalComparison
