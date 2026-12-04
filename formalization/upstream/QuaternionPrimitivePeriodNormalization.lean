import MumfordUpstream.CyclicPeriodMarkedHermitianIsogeny
import MumfordUpstream.QuaternionPeriods

/-! The trace normalization on the manuscript's quaternionic auxiliary
sixfold agrees with the primitive-cover period comparison. -/

namespace Mumford.QuaternionHodgeStructure

open CategoryTheory Module OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM CMAbelianVariety.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open Mumford.Cubic Mumford.CyclicPeriodField MumfordUpstream.CyclicPeriodCompactCurve
open scoped CategoryTheory.MonObj

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable (b : CoverType) {E : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
variable [Algebra (PrimitiveDeckField b) E] [IsScalarTower ℚ (PrimitiveDeckField b) E]
variable [FiniteDimensional (PrimitiveDeckField b) E] (m : MarkedPeriod E)

private abbrev K := PrimitiveDeckField b
private abbrev H := hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem

/-- The binary trace form of the marked auxiliary variety in the same
Hermitian normalization as the compact primitive pairing. -/
def markedAuxiliaryHermitian (x y : E × E) : K b :=
  -(2 * primitiveDeckImaginary b) * Algebra.trace (K b) E
    (m.ξ * TraceForm.cmFieldConjugation E y.1 * x.1 + m.η * TraceForm.cmFieldConjugation E y.2 * x.2)

theorem markedAuxiliaryHermitian_trace (x y : E × E) :
    m.auxiliaryTracePolarization.form x y = Algebra.trace ℚ (K b)
      (markedAuxiliaryHermitian b m x y / (2 * primitiveDeckImaginary b)) := by
  let θ := primitiveDeckImaginary b
  let v := m.ξ * TraceForm.cmFieldConjugation E y.1 * x.1 + m.η * TraceForm.cmFieldConjugation E y.2 * x.2
  have hθ : θ ≠ 0 := by
    intro hz
    have hs := primitiveDeckImaginary_sq b
    change θ ^ 2 = _ at hs
    rw [hz] at hs
    cases b <;> norm_num [primitiveDeckImaginarySquare] at hs
  have hdiv : markedAuxiliaryHermitian b m x y / (2 * θ) = -Algebra.trace (K b) E v := by
    change -(2 * θ) * Algebra.trace (K b) E v / (2 * θ) = _
    field_simp
  rw [hdiv, map_neg, Algebra.trace_trace, m.auxiliaryTracePolarization_form, traceBinary_apply]
  change TraceForm.cmTracePairing E m.ξ x.1 y.1 + TraceForm.cmTracePairing E m.η x.2 y.2 =
    -Algebra.trace ℚ E (m.ξ * TraceForm.cmFieldConjugation E y.1 * x.1 + m.η * TraceForm.cmFieldConjugation E y.2 * x.2)
  rw [map_add, TraceForm.cmTracePairing_skew E m.ξ m.imag_ξ x.1 y.1,
    TraceForm.cmTracePairing_skew E m.η m.imag_η x.2 y.2, TraceForm.cmTracePairing_apply, TraceForm.cmTracePairing_apply]
  ring

omit [IsScalarTower ℚ (PrimitiveDeckField b) E] [FiniteDimensional (PrimitiveDeckField b) E] in
theorem markedAuxiliary_root_isHodgeMap :
    IsHodgeMap (H m) (H m) (scalarEndomorphism (K b) (primitiveDeckRoot b)) := by
  have h : scalarEndomorphism (K b) (primitiveDeckRoot b) (U := E × E) =
      scalarEndomorphism E (algebraMap (K b) E (primitiveDeckRoot b)) (U := E × E) := by
    apply LinearMap.ext
    intro x
    exact (IsScalarTower.algebraMap_smul E (primitiveDeckRoot b) x).symm
  rw [h]
  exact scalar_isHodgeMap E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem _

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (ζ : ℂ) (hζ : ζ ^ b.coverDegree = 1)

/-- In the original quaternion construction the trace normalization and
the Hodge invariance of the deck generator are automatic. -/
theorem markedAuxiliaryHodgeEquiv_of_compact_period (hRoot : IsPrimitiveRoot ζ b.coverDegree)
    (c : ℚ) (hc : c ≠ 0)
    (e : (E × E) ≃ₗ[K b] (compactPeriodRationalPrimitiveProjector b p hp ζ hζ).range)
    (hIso : ∀ x y, compactPrimitiveHermitian b p hp ζ hζ (e x) (e y) =
      algebraMap ℚ (K b) c * markedAuxiliaryHermitian b m x y)
    (hL : ((H m).holomorphic ⊓ Mumford.weightOneCharacter (scalarEndomorphism (K b) (primitiveDeckRoot b)) ζ⁻¹).map
      ((e.restrictScalars ℚ).toLinearMap.baseChange ℂ) = compactPrimitiveMarkedHolomorphicLine b p hp ζ hζ) :
    ∀ x, (e.restrictScalars ℚ).toLinearMap.baseChange ℂ x ∈
      (compactPeriodPrimitiveHodgeStructure b p hp ζ hζ).holomorphic ↔ x ∈ (H m).holomorphic := by
  apply compactPrimitiveHodgeEquiv_of_markedHermitian b p hp ζ hζ hRoot (H m) m.auxiliaryTracePolarization
    (markedAuxiliary_root_isHodgeMap b m) (markedAuxiliaryHermitian b m) 1 c one_ne_zero hc ?_ e hIso hL
  intro x y
  simpa only [one_mul] using markedAuxiliaryHermitian_trace b m x y

/-- The quaternionic auxiliary sixfold and the actual primitive factor
are compared by algebraic maps, once the marked periods agree. -/
theorem markedAuxiliaryIsogeny_of_compact_period (hRoot : IsPrimitiveRoot ζ b.coverDegree)
    (B : CMKnownResults.CM.HodgeRealization (H m))
    (C : CMKnownResults.CM.HodgeRealization (compactPeriodPrimitiveHodgeStructure b p hp ζ hζ))
    (c : ℚ) (hc : c ≠ 0)
    (e : (E × E) ≃ₗ[K b] (compactPeriodRationalPrimitiveProjector b p hp ζ hζ).range)
    (hIso : ∀ x y, compactPrimitiveHermitian b p hp ζ hζ (e x) (e y) =
      algebraMap ℚ (K b) c * markedAuxiliaryHermitian b m x y)
    (hL : ((H m).holomorphic ⊓ Mumford.weightOneCharacter (scalarEndomorphism (K b) (primitiveDeckRoot b)) ζ⁻¹).map
      ((e.restrictScalars ℚ).toLinearMap.baseChange ℂ) = compactPrimitiveMarkedHolomorphicLine b p hp ζ hζ) :
    ∃ (f : C.abelianVariety.toOver ⟶ B.abelianVariety.toOver)
      (g : B.abelianVariety.toOver ⟶ C.abelianVariety.toOver) (r s : ℕ),
      0 < r ∧ 0 < s ∧ IsMonHom f ∧ IsMonHom g ∧
      f ≫ g = (𝟙 C.abelianVariety.toOver) ^ (r * s) ∧
      g ≫ f = (𝟙 B.abelianVariety.toOver) ^ (r * s) ∧
      (∀ x, ((r : ℚ)⁻¹ • AbelianVariety.h1Pullback f) (B.comparison x) = C.comparison (e x)) ∧
      (∀ y, ((s : ℚ)⁻¹ • AbelianVariety.h1Pullback g) (C.comparison y) = B.comparison (e.symm y)) ∧
      ∀ (t : K b) (x : E × E), ((r : ℚ)⁻¹ • AbelianVariety.h1Pullback f) (B.comparison (t • x)) = C.comparison (t • e x) :=
  Mumford.realized_weightOneFieldHodgeEquiv_isogeny (H m) (compactPeriodPrimitiveHodgeStructure b p hp ζ hζ) B C e
    (markedAuxiliaryHodgeEquiv_of_compact_period b m p hp ζ hζ hRoot c hc e hIso hL)

#print axioms markedAuxiliaryHermitian_trace
#print axioms markedAuxiliaryHodgeEquiv_of_compact_period
#print axioms markedAuxiliaryIsogeny_of_compact_period

end

end Mumford.QuaternionHodgeStructure
