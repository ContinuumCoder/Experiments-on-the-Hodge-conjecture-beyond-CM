import MumfordUpstream.MumfordSquare
import MumfordUpstream.ProjectorGalois

/-! # Coefficient conjugation on the geometric abelian square

The two maps in the cup formulas are the actual projection morphisms.
The rationality of the mixed polarization gives the cancellation of the
factor determinants in the two degree-four projectors of Example 4.1.
-/

namespace Mumford.MumfordSquare

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.ScalarDescent.CM
open OAI.AlgebraicGeometry.Betti.Scheme
open Mumford.Contractions Mumford.ExceptionalComparison Mumford.FactorGauge Mumford.ProjectorGalois
open scoped TensorProduct

abbrev firstProjection (A : AbelianVariety) : schemePointSpace (square A).toOver ⟶ schemePointSpace A.toOver :=
  ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPointsFunctor.map (fst A.toOver A.toOver)

abbrev secondProjection (A : AbelianVariety) : schemePointSpace (square A).toOver ⟶ schemePointSpace A.toOver :=
  ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPointsFunctor.map (snd A.toOver A.toOver)

variable {K F : Type*} [Field K] [Algebra ℚ K] [Field F] [Algebra ℚ F]

/-- Upon the explicit split basis and cup comparisons, this proves the
coefficient permutation required by `cubic_weight_cycles_independent_on_square`. -/
theorem projector_conjugate_on_square (A : AbelianVariety) (e : Fin 3 ≃ (F →ₐ[ℚ] K))
    (b : WeightOneWord → K ⊗[ℚ] A.variety.rationalCohomology 1)
    (compare : SplitMatrix K →ₗ[K] K ⊗[ℚ] (square A).rationalCohomology 4)
    (d : ℚ) (c : K) (hc : ∀ i, compare (extendCoefficients (exceptionalProjector i)) =
      (algebraMap ℚ K d * c ^ 2) • projectorCupClass (firstProjection A) (secondProjection A) b i)
    (M : (K ≃ₐ[ℚ] K) → Fin 3 → FactorMatrix K)
    (hword : ∀ τ w, scalarConjugate ℚ K (A.variety.rationalCohomology 1) τ (b w) =
      gaugeWeightOne b (M τ) (w ∘ (embeddingPermutation e τ).symm))
    (p : (square A).rationalCohomology 2) (hp : (1 : K) ⊗ₜ[ℚ] p ≠ 0)
    (hpol : c • polarizationCupClass (firstProjection A) (secondProjection A) b = (1 : K) ⊗ₜ[ℚ] p) :
    ∀ τ i, scalarConjugate ℚ K ((square A).rationalCohomology 4) τ
      (compare (extendCoefficients (exceptionalProjector i))) =
        compare (extendCoefficients (exceptionalProjector (embeddingPermutation e τ i))) := by
  intro τ i
  exact comparison_projectors_conjugate_of_rational_polarization (firstProjection A) (secondProjection A)
    b compare d c hc τ (embeddingPermutation e τ) (M τ) (hword τ) p hp hpol i

end

#print axioms projector_conjugate_on_square

end Mumford.MumfordSquare
