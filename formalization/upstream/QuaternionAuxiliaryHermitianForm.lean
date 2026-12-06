import MumfordUpstream.QuaternionPeriods
import MumfordUpstream.CyclicPeriodPrimitiveNormClass

/-! The weight-one trace form of the marked auxiliary sixfold. -/

namespace Mumford.QuaternionHodgeStructure

open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open Mumford.Cubic Mumford.CyclicPeriodField MumfordUpstream.CyclicPeriodCompactCurve

noncomputable section

variable (b : CoverType) {E : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
variable [Algebra (PrimitiveDeckField b) E] [IsScalarTower ℚ (PrimitiveDeckField b) E]
variable [FiniteDimensional (PrimitiveDeckField b) E] (m : MarkedPeriod E)

private abbrev K := PrimitiveDeckField b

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

#print axioms markedAuxiliaryHermitian_trace

end

end Mumford.QuaternionHodgeStructure
