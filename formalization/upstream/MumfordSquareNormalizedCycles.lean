import MumfordUpstream.MumfordSquareExceptionalCycles
import MumfordUpstream.MumfordSquareRationalGauge
import MumfordUpstream.FiniteGaugeTransport

/-! # The exceptional cycles with the rational polarization normalization -/

namespace Mumford.MumfordSquare

open Module OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.ScalarDescent.CM
open OAI.AlgebraicGeometry.Albanese.Construction.SegreClosed (abelianProduct)
open Mumford.GeometricCorrespondences Mumford.PairingCycleConstruction
open Mumford.Contractions Mumford.ExteriorTensor Mumford.FactorGauge Mumford.ProjectorGalois
open Mumford.QuaternionTriple (coordinateCoefficientTransport)
open Mumford.ExteriorSquare (HodgeOne CupComparison FactorWord factorAction)
open scoped TensorProduct

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

variable (K : Type*) [Field K] [Algebra ℚ K] [CharZero K] [FiniteDimensional ℚ K] [IsGalois ℚ K]

/-- The rational polarization fixes the normalization of the two exceptional
cycles. The arithmetic word transport and the geometric crossed cup
comparison supply their input over the splitting field. -/
theorem cubic_weight_cycles_of_rational_polarization_of_crossed_classes
    (k : K →ₐ[ℚ] ℂ) (F : Type*) [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (hF : finrank ℚ F = 3) (e : Fin 3 ≃ (F →ₐ[ℚ] K)) (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ))
    (hlabels : ∀ i, labels i = k.comp (e i))
    (μ : F) (hμ : μ ∉ Set.range (algebraMap ℚ F))
    (A : AbelianVariety) {idx : Type} [Fintype idx] [LinearOrder idx] [LinearOrder (Fin 2 × idx)]
    {H : HodgeOne A} (J : HodgeOne (abelianProduct A A))
    (h₁ : H.holomorphic = A.h1Holomorphic) (h₂ : H.antiholomorphic = A.h1Antiholomorphic)
    (j₁ : J.holomorphic = (abelianProduct A A).h1Holomorphic)
    (j₂ : J.antiholomorphic = (abelianProduct A A).h1Antiholomorphic)
    (C : CupComparison A H) (b₀ : Basis idx ℚ (A.variety.rationalCohomology 1))
    (b : Basis FactorWord K (extendedH1 K A))
    (d : Basis FactorWord ℂ (extendedH1 ℂ A))
    (hb : ∀ w, Mumford.HodgeCircle.extendCoefficients k _ (b w) = d w)
    (hgroup : ∀ M : Fin 3 → Matrix (Fin 2) (Fin 2) K, (∀ l, (M l).det = 1) →
      ∃ S : extendedH1 ℂ A ≃ₗ[ℂ] extendedH1 ℂ A,
        (∀ x, Mumford.HodgeCircle.extendCoefficients k _ (factorAction b M x) =
          S (Mumford.HodgeCircle.extendCoefficients k _ x)) ∧
        S ∈ Mumford.HodgeCircle.rationalAlgebraicHodgeGroup H b₀)
    (pclass : A.variety.rationalCohomology 2) (hp : A.variety.IsRationalHodgeClass 1 pclass) (hne : pclass ≠ 0)
    (hword : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ (g : Fin 3 → (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (c : ℂ),
      ∀ x, d.equivFun (scalarConjugate ℚ ℂ (A.variety.rationalCohomology 1) σ x) = c •
        coordinateCoefficientTransport σ.toRingEquiv (embeddingPermutation labels σ) g (d.equivFun x))
    (hcycle : ∀ q,
      (2 * squarePolarizationScalar K A C b₀ b pclass) ^ 2 •
        squareOperatorComparison K A C b₀ b (extendCoefficients (crossedEndomorphism q)) ∈
          coefficientCycleClasses K (square A) 2) :
    ∃ z : Fin 2 → RationalDimensionCycle (square A) 2,
      (∀ j, ∑ i, e i (if j = 0 then μ else μ ^ 2) • ((2 * squarePolarizationScalar K A C b₀ b pclass) ^ 2 •
        squareOperatorComparison K A C b₀ b (extendCoefficients (exceptionalProjector i))) =
        (1 : K) ⊗ₜ[ℚ] (square A).rationalCycleClass 2 (z j)) ∧
      LinearIndependent ℚ (fun j => (squareDivisorProducts A).mkQ ((square A).rationalCycleClass 2 (z j))) := by
  let a := squarePolarizationScalar K A C b₀ b pclass
  obtain ⟨a', ha'⟩ := polarizationCoordinates_of_splitAction K k A C b₀ b hgroup pclass hp
  have ha : a = a' := squarePolarizationScalar_eq_of_coordinates K A C b₀ b pclass a' ha'
  have ha'' := ha'.trans (congrArg (fun s : K => s • (Mumford.ExteriorInvariants.polarizationVector :
    Mumford.ExteriorInvariants.FourfoldWord → K)) ha.symm)
  obtain ⟨p, hc, hp0, hpol⟩ := native_mixed_polarization_normalization_of_coordinates A C b₀ b pclass hp hne a ha''
  have hnorm : (2 * a) ^ 2 ≠ 0 := pow_ne_zero _ hc
  have hgal (τ : K ≃ₐ[ℚ] K) (i : Fin 3) : scalarConjugate ℚ K ((square A).rationalCohomology 4) τ
      ((2 * a) ^ 2 • squareOperatorComparison K A C b₀ b (extendCoefficients (exceptionalProjector i))) =
        (2 * a) ^ 2 • squareOperatorComparison K A C b₀ b
          (extendCoefficients (exceptionalProjector (embeddingPermutation e τ i))) := by
    obtain ⟨M, hM⟩ := finiteGauge_of_quaternion_action k e labels hlabels b d hb hword τ
    apply scaledSquareOperatorComparison_exceptional_conjugate A C b₀ b (2 * a) τ
      (embeddingPermutation e τ) M _ p hp0 hpol i
    intro w
    simpa only [gaugeWeightOne, booleanWordBasis_apply, booleanSplitBasis] using hM w
  exact cubic_weight_cycles_on_native_square_of_crossed_classes K k F hF e μ hμ A J h₁ h₂ j₁ j₂ C b₀ b
    hgroup pclass hp hne ((2 * a) ^ 2) hnorm hcycle hgal

/-- Explicitly given source correspondences and kernels realize the
crossed cycle classes in the rational polarization normalization. -/
theorem cubic_weight_cycles_of_rational_polarization
    (k : K →ₐ[ℚ] ℂ) (F : Type*) [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (hF : finrank ℚ F = 3) (e : Fin 3 ≃ (F →ₐ[ℚ] K)) (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ))
    (hlabels : ∀ i, labels i = k.comp (e i))
    (μ : F) (hμ : μ ∉ Set.range (algebraMap ℚ F))
    (A B E : AbelianVariety) {idx : Type} [Fintype idx] [LinearOrder idx] [LinearOrder (Fin 2 × idx)]
    {H : HodgeOne A} (J : HodgeOne (abelianProduct A A))
    (h₁ : H.holomorphic = A.h1Holomorphic) (h₂ : H.antiholomorphic = A.h1Antiholomorphic)
    (j₁ : J.holomorphic = (abelianProduct A A).h1Holomorphic)
    (j₂ : J.antiholomorphic = (abelianProduct A A).h1Antiholomorphic)
    (C : CupComparison A H) (b₀ : Basis idx ℚ (A.variety.rationalCohomology 1))
    (b : Basis FactorWord K (extendedH1 K A))
    (d : Basis FactorWord ℂ (extendedH1 ℂ A))
    (hb : ∀ w, Mumford.HodgeCircle.extendCoefficients k _ (b w) = d w)
    (hgroup : ∀ M : Fin 3 → Matrix (Fin 2) (Fin 2) K, (∀ l, (M l).det = 1) →
      ∃ S : extendedH1 ℂ A ≃ₗ[ℂ] extendedH1 ℂ A,
        (∀ x, Mumford.HodgeCircle.extendCoefficients k _ (factorAction b M x) =
          S (Mumford.HodgeCircle.extendCoefficients k _ x)) ∧
        S ∈ Mumford.HodgeCircle.rationalAlgebraicHodgeGroup H b₀)
    (pclass : A.variety.rationalCohomology 2) (hp : A.variety.IsRationalHodgeClass 1 pclass) (hne : pclass ≠ 0)
    (hword : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ (g : Fin 3 → (Matrix (Fin 2) (Fin 2) ℂ)ˣ) (c : ℂ),
      ∀ x, d.equivFun (scalarConjugate ℚ ℂ (A.variety.rationalCohomology 1) σ x) = c •
        coordinateCoefficientTransport σ.toRingEquiv (embeddingPermutation labels σ) g (d.equivFun x))
    (D : Profile → ∀ j : Fin 5, Fin 2 → K ⊗[ℚ] RationalDimensionCycle (pairingVariety B E j) 1)
    (Γ : Profile → Correspondence (sourceVariety B E) (square A) 10 2)
    (kernel : ∀ b, K ⊗[ℚ] RationalDimensionCycle (Γ b).product (Γ b).codimension)
    (identifies : ∀ q, (Γ q).actionWithCoefficients K (kernel q) (pairingProductClass K B E q (D q)) =
      (2 * squarePolarizationScalar K A C b₀ b pclass) ^ 2 •
        squareOperatorComparison K A C b₀ b (extendCoefficients (crossedEndomorphism q))) :
    ∃ z : Fin 2 → RationalDimensionCycle (square A) 2,
      (∀ j, ∑ i, e i (if j = 0 then μ else μ ^ 2) • ((2 * squarePolarizationScalar K A C b₀ b pclass) ^ 2 •
        squareOperatorComparison K A C b₀ b (extendCoefficients (exceptionalProjector i))) =
        (1 : K) ⊗ₜ[ℚ] (square A).rationalCycleClass 2 (z j)) ∧
      LinearIndependent ℚ (fun j => (squareDivisorProducts A).mkQ ((square A).rationalCycleClass 2 (z j))) := by
  refine cubic_weight_cycles_of_rational_polarization_of_crossed_classes K k F hF e labels hlabels μ hμ
    A J h₁ h₂ j₁ j₂ C b₀ b d hb hgroup pclass hp hne hword ?_
  intro q
  rw [← identifies]
  exact Correspondence.actionWithCoefficients_preserves_cycles K (Γ q) (kernel q) _
    (pairingProductClass_algebraic K B E q (D q))

#print axioms cubic_weight_cycles_of_rational_polarization
#print axioms cubic_weight_cycles_of_rational_polarization_of_crossed_classes

end

end Mumford.MumfordSquare
