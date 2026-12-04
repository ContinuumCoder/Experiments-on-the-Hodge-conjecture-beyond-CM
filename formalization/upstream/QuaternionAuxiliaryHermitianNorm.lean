import MumfordUpstream.QuaternionAuxiliaryTraceBasis
import MumfordUpstream.QuaternionPrimitivePeriodNormalization
import Mathlib.LinearAlgebra.Basis.Prod

/-! The split corestriction supplies the negative-determinant norm of
the actual marked auxiliary Hermitian form. -/

namespace Mumford.QuaternionHodgeStructure

open Matrix Module Mumford.Cubic Mumford.CyclicPeriodField
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.ComplexMultiplication.CM

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

variable (b : CoverType) {F E : Type}
  [Field F] [NumberField F] [Algebra ℚ F] [NumberField.IsTotallyReal F]
  [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [Algebra F E] [IsScalarTower ℚ F E]

private abbrev K := PrimitiveDeckField b
variable [Algebra (K b) ℂ] [IsScalarTower ℚ (K b) ℂ]
  [Algebra (K b) E] [IsScalarTower ℚ (K b) E] [FiniteDimensional (K b) E]

variable (τ : Fin 3 ≃ (E →ₐ[K b] ℂ)) (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ))
  (hLabels : ∀ i x, τ i (algebraMap F E x) = labels i x)

include τ labels hLabels in
private theorem conjugate_cubicElement (x : F) :
    TraceForm.cmFieldConjugation E (algebraMap F E x) = algebraMap F E x := by
  apply (τ 0).injective
  have h₀ := TraceForm.cmFieldConjugation_embedding E ((τ 0).restrictScalars ℚ) (algebraMap F E x)
  have h₁ := NumberField.IsTotallyReal.complexEmbedding_isReal (labels 0).toRingHom
  have h₂ := RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.mp h₁) x
  change τ 0 (TraceForm.cmFieldConjugation E (algebraMap F E x)) = star (τ 0 (algebraMap F E x)) at h₀
  change τ 0 (TraceForm.cmFieldConjugation E (algebraMap F E x)) = τ 0 (algebraMap F E x)
  rw [h₀, hLabels 0 x]
  exact h₂

private def auxScale (ν : K b) : K b := -(2 * primitiveDeckImaginary b) * ν

private theorem auxScale_conjugate (ν : K b) (hν : primitiveDeckConjugation b ν = -ν) :
    primitiveDeckConjugation b (auxScale b ν) = auxScale b ν := by
  rw [auxScale, map_mul, map_neg, map_mul, map_ofNat, primitiveDeckImaginary_conjugation, hν]
  ring

private theorem auxScale_ne_zero (ν : K b) (hν : ν ≠ 0) : auxScale b ν ≠ 0 := by
  refine mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero ?_)) hν
  intro he
  have h := primitiveDeckImaginary_sq b
  rw [he] at h
  have hd : primitiveDeckImaginarySquare b ≠ 0 := by
    cases b <;> norm_num [primitiveDeckImaginarySquare]
  apply hd
  apply (algebraMap ℚ (K b)).injective
  simpa using h.symm

include τ labels hLabels in
private theorem markedAuxiliaryHermitian_binaryEntries (m : MarkedPeriod E)
    (ν : K b) (t a : F)
    (hξ : m.ξ = algebraMap (K b) E ν * algebraMap F E t)
    (hη : m.η = -(algebraMap F E a * m.ξ)) (x y : F × F) :
    markedAuxiliaryHermitian b m
      (algebraMap F E x.1,algebraMap F E x.2) (algebraMap F E y.1,algebraMap F E y.2) =
      auxScale b ν * algebraMap ℚ (K b) (Algebra.trace ℚ F
        (t * x.1 * y.1 + (t * -a) * x.2 * y.2)) := by
  have h (w : F) : Algebra.trace (K b) E (algebraMap (K b) E ν * algebraMap F E w) =
      ν * algebraMap ℚ (K b) (Algebra.trace ℚ F w) := by
    rw [← Algebra.smul_def, map_smul, trace_cubic_element_over_quadratic τ labels hLabels]
    rfl
  rw [markedAuxiliaryHermitian, conjugate_cubicElement b τ labels hLabels y.1,
    conjugate_cubicElement b τ labels hLabels y.2, hη, hξ]
  have he :
      (algebraMap (K b) E ν * algebraMap F E t) * algebraMap F E y.1 * algebraMap F E x.1 +
        -(algebraMap F E a * (algebraMap (K b) E ν * algebraMap F E t)) *
          algebraMap F E y.2 * algebraMap F E x.2 =
      algebraMap (K b) E ν * algebraMap F E (t * x.1 * y.1 + (t * -a) * x.2 * y.2) := by
    simp only [map_add, map_mul, map_neg]
    ring
  rw [he,h,auxScale]
  simp only [mul_assoc]

include τ labels hLabels in
/-- Trace entries on vectors whose coordinates lie in the real cubic field. -/
theorem markedAuxiliaryHermitian_cubic_entries (m : MarkedPeriod E)
    (ν : K b) (t a : F)
    (hξ : m.ξ = algebraMap (K b) E ν * algebraMap F E t)
    (hη : m.η = -(algebraMap F E a * m.ξ)) (x y : F × F) :
    markedAuxiliaryHermitian b m
      (algebraMap F E x.1,algebraMap F E x.2) (algebraMap F E y.1,algebraMap F E y.2) =
      (-(2 * primitiveDeckImaginary b) * ν) * algebraMap ℚ (K b) (Algebra.trace ℚ F
        (t * x.1 * y.1 + (t * -a) * x.2 * y.2)) :=
  markedAuxiliaryHermitian_binaryEntries b τ labels hLabels m ν t a hξ hη x y

def markedAuxiliaryHermitianGram {ι : Type} (m : MarkedPeriod E) (e : Basis ι (K b) (E × E)) :
    Matrix ι ι (K b) :=
  Matrix.of fun i j => markedAuxiliaryHermitian b m (e j) (e i)

/-- The Gram matrix on the two extended cubic bases is the weighted
field-trace matrix with the alternating normalization removed. -/
theorem markedAuxiliaryHermitianGram_prod (m : MarkedPeriod E) (ν : K b) (t a : F)
    (hξ : m.ξ = algebraMap (K b) E ν * algebraMap F E t)
    (hη : m.η = -(algebraMap F E a * m.ξ)) (e : Basis (Fin 3) ℚ F)
    (hE : finrank (K b) E = 3) :
    let e' := extendedCubicBasis τ labels hLabels e hE
    markedAuxiliaryHermitianGram b m (e'.prod e') =
      (-(2 * primitiveDeckImaginary b) * ν) •
        (algebraMap ℚ (K b)).mapMatrix (TraceNorm.binaryTraceMatrix e t a) := by
  let e' := extendedCubicBasis τ labels hLabels e hE
  apply Matrix.ext
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · change markedAuxiliaryHermitian b m (e'.prod e' (Sum.inl j)) (e'.prod e' (Sum.inl i)) =
      auxScale b ν * algebraMap ℚ (K b) (Algebra.trace ℚ F (t * e i * e j))
    have h := markedAuxiliaryHermitian_binaryEntries b τ labels hLabels m ν t a hξ hη (e j,0) (e i,0)
    simpa only [e', Basis.prod_apply, Sum.elim_inl, Function.comp_apply, LinearMap.inl_apply,
      extendedCubicBasis_apply, Prod.fst, Prod.snd, map_zero, mul_zero, add_zero,
      mul_right_comm t (e j)] using h
  · change markedAuxiliaryHermitian b m (e'.prod e' (Sum.inr j)) (e'.prod e' (Sum.inl i)) =
      auxScale b ν * algebraMap ℚ (K b) 0
    have h := markedAuxiliaryHermitian_binaryEntries b τ labels hLabels m ν t a hξ hη (0,e j) (e i,0)
    simpa only [e', Basis.prod_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      LinearMap.inl_apply, LinearMap.inr_apply, extendedCubicBasis_apply, Prod.fst, Prod.snd,
      map_zero, mul_zero, zero_mul, add_zero] using h
  · change markedAuxiliaryHermitian b m (e'.prod e' (Sum.inl j)) (e'.prod e' (Sum.inr i)) =
      auxScale b ν * algebraMap ℚ (K b) 0
    have h := markedAuxiliaryHermitian_binaryEntries b τ labels hLabels m ν t a hξ hη (e j,0) (0,e i)
    simpa only [e', Basis.prod_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      LinearMap.inl_apply, LinearMap.inr_apply, extendedCubicBasis_apply, Prod.fst, Prod.snd,
      map_zero, mul_zero, zero_mul, add_zero] using h
  · change markedAuxiliaryHermitian b m (e'.prod e' (Sum.inr j)) (e'.prod e' (Sum.inr i)) =
      auxScale b ν * algebraMap ℚ (K b) (Algebra.trace ℚ F ((t * -a) * e i * e j))
    have h := markedAuxiliaryHermitian_binaryEntries b τ labels hLabels m ν t a hξ hη (0,e j) (0,e i)
    simpa only [e', Basis.prod_apply, Sum.elim_inr, Function.comp_apply, LinearMap.inr_apply,
      extendedCubicBasis_apply, Prod.fst, Prod.snd, map_zero, mul_zero, zero_mul, zero_add,
      mul_right_comm (t * -a) (e j)] using h

include τ labels hLabels in
/-- For the marked sixfold of the quaternion construction, the norm
witness from split corestriction gives the required class in the
literal Hermitian Gram matrix. -/
theorem markedAuxiliaryHermitian_negativeDetNorm (m : MarkedPeriod E) (ν : K b) (t a : F)
    (hν₀ : ν ≠ 0) (hν : primitiveDeckConjugation b ν = -ν) (ht : t ≠ 0)
    (hξ : m.ξ = algebraMap (K b) E ν * algebraMap F E t)
    (hη : m.η = -(algebraMap F E a * m.ξ))
    (e : Basis (Fin 3) ℚ F) (hE : finrank (K b) E = 3)
    (z : K b) (hz₀ : z ≠ 0) (hz : Algebra.norm ℚ z = Algebra.norm ℚ a) :
    ∃ f : Basis (Fin 6) (K b) (E × E),
      NegativeDeterminantIsNorm b (markedAuxiliaryHermitianGram b m f) := by
  let e' := extendedCubicBasis τ labels hLabels e hE
  let f := (e'.prod e').reindex (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6)
  let q := auxScale b ν
  let c := Algebra.discr ℚ e * Algebra.norm ℚ t
  let k := algebraMap ℚ (K b)
  have hq : q ≠ 0 := auxScale_ne_zero b ν hν₀
  have hc : c ≠ 0 := mul_ne_zero (Algebra.discr_not_zero_of_basis ℚ e)
    ((Algebra.norm_ne_zero_iff_of_basis e).2 ht)
  have hf : markedAuxiliaryHermitianGram b m f = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (markedAuxiliaryHermitianGram b m (e'.prod e')) := by
    ext i j
    simp [markedAuxiliaryHermitianGram, f]
  have hdet : (markedAuxiliaryHermitianGram b m f).det =
      q^6 * k (c^2 * (-Algebra.norm ℚ a)) := by
    rw [hf, Matrix.det_reindex_self, markedAuxiliaryHermitianGram_prod b τ labels hLabels m ν t a hξ hη e hE,
      Matrix.det_smul, ← RingHom.map_det, TraceNorm.det_binaryTraceMatrix]
    simp [q, auxScale, c, k]
  refine ⟨f, q^3 * k c * z, mul_ne_zero (mul_ne_zero (pow_ne_zero _ hq) ((map_ne_zero k).mpr hc)) hz₀, ?_⟩
  have hq' : primitiveDeckConjugation b q = q := auxScale_conjugate b ν hν
  have hc' : primitiveDeckConjugation b (k c) = k c := (primitiveDeckConjugation b).commutes c
  calc
    k (Algebra.norm ℚ (q^3 * k c * z)) =
        q^6 * (k c)^2 * (primitiveDeckConjugation b z * z) := by
      rw [primitiveDeck_norm]
      simp only [map_mul, map_pow, hq', hc']
      ring
    _ = -(markedAuxiliaryHermitianGram b m f).det := by
      rw [← primitiveDeck_norm, hz,hdet]
      simp only [map_mul, map_pow, map_neg]
      ring

#print axioms markedAuxiliaryHermitian_binaryEntries
#print axioms markedAuxiliaryHermitian_negativeDetNorm

end

end Mumford.QuaternionHodgeStructure
