import MumfordUpstream.MumfordSquareOperatorComparison
import MumfordUpstream.MumfordSquareKunneth

/-! # The divisor quotient for the two rational exceptional cycles -/

namespace Mumford.MumfordSquare

open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.ScalarDescent.CM
open OAI.AlgebraicGeometry.Albanese.Construction.SegreClosed (abelianProduct)
open Mumford.GeometricCorrespondences Mumford.PairingCycleConstruction
open Mumford.Contractions Mumford.ExceptionalComparison Mumford.ActualDivisorSquare
open Mumford.ExteriorInvariants Mumford.ExteriorTensor Mumford.BalancedInvariants
open Mumford.ExteriorSquare (HodgeOne CupComparison FactorWord factorAction geometricCupComparison)
open scoped TensorProduct

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable (K : Type*) [Field K] [Algebra ℚ K] [CharZero K] [FiniteDimensional ℚ K] [IsGalois ℚ K]

/-- The original two cubic weights produce cycles independent of the entire
span of divisor products under the stated geometric crossed comparison.
The two divisor products follow from the split action and the actual
polarization, addition, and Künneth comparisons. -/
theorem cubic_weight_cycles_on_native_square_of_crossed_classes
    (k : K →ₐ[ℚ] ℂ)
    (F : Type*) [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (hF : Module.finrank ℚ F = 3) (e : Fin 3 ≃ (F →ₐ[ℚ] K))
    (μ : F) (hμ : μ ∉ Set.range (algebraMap ℚ F))
    (A : AbelianVariety) {idx : Type} [Fintype idx] [LinearOrder idx] [LinearOrder (Fin 2 × idx)]
    {H : HodgeOne A} (J : HodgeOne (abelianProduct A A))
    (h₁ : H.holomorphic = A.h1Holomorphic) (h₂ : H.antiholomorphic = A.h1Antiholomorphic)
    (j₁ : J.holomorphic = (abelianProduct A A).h1Holomorphic)
    (j₂ : J.antiholomorphic = (abelianProduct A A).h1Antiholomorphic)
    (C : CupComparison A H) (b₀ : Module.Basis idx ℚ (A.variety.rationalCohomology 1))
    (b : Module.Basis FactorWord K (extendedH1 K A))
    (hgroup : ∀ M : Fin 3 → Matrix (Fin 2) (Fin 2) K, (∀ l, (M l).det = 1) →
      ∃ S : extendedH1 ℂ A ≃ₗ[ℂ] extendedH1 ℂ A,
        (∀ x, Mumford.HodgeCircle.extendCoefficients k _ (factorAction b M x) =
          S (Mumford.HodgeCircle.extendCoefficients k _ x)) ∧
        S ∈ Mumford.HodgeCircle.rationalAlgebraicHodgeGroup H b₀)
    (pclass : A.variety.rationalCohomology 2) (hp : A.variety.IsRationalHodgeClass 1 pclass) (hne : pclass ≠ 0)
    (s : K) (hs : s ≠ 0)
    (hcycle : ∀ q, s • squareOperatorComparison K A C b₀ b (extendCoefficients (crossedEndomorphism q)) ∈
      coefficientCycleClasses K (square A) 2)
    (hclass : ∀ g i, scalarConjugate ℚ K ((square A).rationalCohomology 4) g
      (s • squareOperatorComparison K A C b₀ b (extendCoefficients (exceptionalProjector i))) =
        s • squareOperatorComparison K A C b₀ b (extendCoefficients (exceptionalProjector (embeddingPermutation e g i)))) :
    ∃ z : Fin 2 → RationalDimensionCycle (square A) 2,
      (∀ j, ∑ i, e i (if j = 0 then μ else μ ^ 2) •
        (s • squareOperatorComparison K A C b₀ b (extendCoefficients (exceptionalProjector i))) =
        (1 : K) ⊗ₜ[ℚ] (square A).rationalCycleClass 2 (z j)) ∧
      LinearIndependent ℚ (fun j => (squareDivisorProducts A).mkQ ((square A).rationalCycleClass 2 (z j))) := by
  let compare := s • squareOperatorComparison K A C b₀ b
  have hdim := square_hodgeTwo_finrank_le_three_of_factorAction k A H J
    (geometricCupComparison (abelianProduct A A) J j₁ j₂) h₁ h₂ j₁ j₂ b₀ b hgroup
  have hcompare (m : projectorSpan K) : squareBilinearCoordinates K A C b₀ b (compare m.val) =
      s • ((gramMatrix : FourfoldMatrix K) * reindexExterior m.val) := by
    simp only [compare, LinearMap.smul_apply, map_smul, squareOperatorComparison_bilinear]
  have hcomponent (m : SplitMatrix K) : compare m ∈ ((nativeSquareExternal22 A).baseChange K).range := by
    simp only [compare, LinearMap.smul_apply]
    exact Submodule.smul_mem _ s (squareOperatorComparison_mem_middle K A C b₀ b m)
  have hi : Function.Injective (compare.comp (projectorSpan K).subtype) := by
    intro x y h
    apply Subtype.ext
    apply exteriorBilinearComparison_injective
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h
    have he := congrArg (squareBilinearCoordinates K A C b₀ b) h
    rw [hcompare x, hcompare y] at he
    simpa only [smul_smul, inv_mul_cancel₀ hs, one_smul] using congrArg (s⁻¹ • ·) he
  have hcrossed (q : Profile) : compare (extendCoefficients (crossedEndomorphism q)) ∈
      coefficientCycleClasses K (square A) 2 := by
    simpa only [compare, LinearMap.smul_apply] using hcycle q
  have hconjugate (g : K ≃ₐ[ℚ] K) (i : Fin 3) :
      scalarConjugate ℚ K ((square A).rationalCohomology 4) g
        (compare (extendCoefficients (exceptionalProjector i))) =
          compare (extendCoefficients (exceptionalProjector (embeddingPermutation e g i))) := by
    simp only [compare, LinearMap.smul_apply]
    exact hclass g i
  have hdiv (z : (square A).rationalCohomology 4) (hz : z ∈ squareDivisorProducts A) :
      (nativeSquareProjector22 A).baseChange K ((1 : K) ⊗ₜ[ℚ] z) ∈
        Submodule.span K {compare (extendCoefficients trivialProjector), compare (extendCoefficients exteriorProjection)} := by
    obtain ⟨u, v, huv⟩ := square_divisor_products_bilinear K k A C b₀ b hgroup hdim pclass hp hne z hz
    let M : projectorSpan K := (s⁻¹ * u) • trivialBlock + (s⁻¹ * v) • exteriorBlock
    let z' := (nativeSquareProjector22 A).baseChange K ((1 : K) ⊗ₜ[ℚ] z)
    have hz' : z' ∈ ((nativeSquareExternal22 A).baseChange K).range := by
      refine ⟨(nativeSquareKunneth22 A).baseChange K ((1 : K) ⊗ₜ[ℚ] z), ?_⟩
      simp only [z', nativeSquareProjector22, LinearMap.baseChange_comp, LinearMap.comp_apply]
    have h : z' = compare M.val := by
      apply squareBilinearCoordinates_injOn_middle K A C b₀ b hz' (hcomponent M.val)
      unfold z'
      rw [squareBilinearCoordinates_projector22, huv, hcompare M]
      change _ = s • ((gramMatrix : FourfoldMatrix K) * reindexExterior
        ((s⁻¹ * u) • extendCoefficients trivialProjector + (s⁻¹ * v) • extendCoefficients exteriorProjection))
      rw [divisorProjector_to_bilinear]
      simp only [smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
    change z' ∈ _
    rw [h, Submodule.mem_span_pair]
    refine ⟨s⁻¹ * u, s⁻¹ * v, ?_⟩
    change (s⁻¹ * u) • compare (extendCoefficients trivialProjector) + (s⁻¹ * v) • compare (extendCoefficients exteriorProjection) =
      compare ((s⁻¹ * u) • extendCoefficients trivialProjector + (s⁻¹ * v) • extendCoefficients exteriorProjection)
    rw [map_add, map_smul, map_smul]
  have hfix (i : Fin 3) : (nativeSquareProjector22 A).baseChange K
      (compare (extendCoefficients (exceptionalProjector i))) = compare (extendCoefficients (exceptionalProjector i)) := by
    obtain ⟨z, hz⟩ := hcomponent (extendCoefficients (exceptionalProjector i))
    rw [← hz, nativeSquareProjector22_external_baseChange]
  obtain ⟨z, hweights, hind⟩ := cubic_weight_cycles_independent_of_crossed_classes K F hF e μ hμ
    A compare hi hcrossed hconjugate (squareDivisorProducts A) ((nativeSquareProjector22 A).baseChange K) hfix hdiv
  refine ⟨z, ?_, hind⟩
  intro j
  have hc (m : SplitMatrix K) : compare m = s • squareOperatorComparison K A C b₀ b m := by
    simp only [compare, LinearMap.smul_apply]
  calc
    _ = ∑ i, e i (if j = 0 then μ else μ ^ 2) • compare (extendCoefficients (exceptionalProjector i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hc]
    _ = _ := hweights j

/-- Explicit source correspondences give the crossed cycle classes used
in the native quotient by products of divisors. -/
theorem cubic_weight_cycles_on_native_square
    (k : K →ₐ[ℚ] ℂ)
    (F : Type*) [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (hF : Module.finrank ℚ F = 3) (e : Fin 3 ≃ (F →ₐ[ℚ] K))
    (μ : F) (hμ : μ ∉ Set.range (algebraMap ℚ F))
    (A B E : AbelianVariety) {idx : Type} [Fintype idx] [LinearOrder idx] [LinearOrder (Fin 2 × idx)]
    {H : HodgeOne A} (J : HodgeOne (abelianProduct A A))
    (h₁ : H.holomorphic = A.h1Holomorphic) (h₂ : H.antiholomorphic = A.h1Antiholomorphic)
    (j₁ : J.holomorphic = (abelianProduct A A).h1Holomorphic)
    (j₂ : J.antiholomorphic = (abelianProduct A A).h1Antiholomorphic)
    (C : CupComparison A H) (b₀ : Module.Basis idx ℚ (A.variety.rationalCohomology 1))
    (b : Module.Basis FactorWord K (extendedH1 K A))
    (hgroup : ∀ M : Fin 3 → Matrix (Fin 2) (Fin 2) K, (∀ l, (M l).det = 1) →
      ∃ S : extendedH1 ℂ A ≃ₗ[ℂ] extendedH1 ℂ A,
        (∀ x, Mumford.HodgeCircle.extendCoefficients k _ (factorAction b M x) =
          S (Mumford.HodgeCircle.extendCoefficients k _ x)) ∧
        S ∈ Mumford.HodgeCircle.rationalAlgebraicHodgeGroup H b₀)
    (pclass : A.variety.rationalCohomology 2) (hp : A.variety.IsRationalHodgeClass 1 pclass) (hne : pclass ≠ 0)
    (s : K) (hs : s ≠ 0)
    (D : Profile → ∀ j : Fin 5, Fin 2 → K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1)
    (Γ : Profile → Correspondence (sourceVariety B E) (square A) 10 2)
    (kernel : ∀ b, K ⊗[ℚ] RationalDimensionCycle (Γ b).product (Γ b).codimension)
    (identifies : ∀ q, (Γ q).actionWithCoefficients K (kernel q) (pairingProductClass K B E q (D q)) =
      s • squareOperatorComparison K A C b₀ b (extendCoefficients (crossedEndomorphism q)))
    (hclass : ∀ g i, scalarConjugate ℚ K ((square A).rationalCohomology 4) g
      (s • squareOperatorComparison K A C b₀ b (extendCoefficients (exceptionalProjector i))) =
        s • squareOperatorComparison K A C b₀ b (extendCoefficients (exceptionalProjector (embeddingPermutation e g i)))) :
    ∃ z : Fin 2 → RationalDimensionCycle (square A) 2,
      (∀ j, ∑ i, e i (if j = 0 then μ else μ ^ 2) •
        (s • squareOperatorComparison K A C b₀ b (extendCoefficients (exceptionalProjector i))) =
        (1 : K) ⊗ₜ[ℚ] (square A).rationalCycleClass 2 (z j)) ∧
      LinearIndependent ℚ (fun j => (squareDivisorProducts A).mkQ ((square A).rationalCycleClass 2 (z j))) := by
  refine cubic_weight_cycles_on_native_square_of_crossed_classes K k F hF e μ hμ A J h₁ h₂ j₁ j₂
    C b₀ b hgroup pclass hp hne s hs ?_ hclass
  intro q
  rw [← identifies]
  exact Correspondence.actionWithCoefficients_preserves_cycles K (Γ q) (kernel q) _
    (pairingProductClass_algebraic K B E q (D q))

#print axioms cubic_weight_cycles_on_native_square
#print axioms cubic_weight_cycles_on_native_square_of_crossed_classes

end

end Mumford.MumfordSquare
