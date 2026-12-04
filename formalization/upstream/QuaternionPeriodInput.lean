import Mumford.RealEmbeddings
import MumfordUpstream.QuaternionPeriods

/-! # The weak-approximation scale of the quaternionic form

For the form `⟨1, -b⟩`, choose a single element `t` of the real cubic
field. Its two compact values are negative and its split value has the
sign that makes the marked line positive. Multiplication by the imaginary
coefficient gives the actual two trace coefficients of §3.
-/

namespace Mumford.QuaternionHodgeStructure

noncomputable section

open OAI.AlgebraicGeometry.ComplexMultiplication
open EmbeddingHodgeType.CM OAI.AlgebraicGeometry.ComplexMultiplication.CM
open Mumford.BinaryPeriod
open scoped Classical

variable {F E : Type} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
  [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]

omit [FiniteDimensional ℚ F] in
private theorem pure_conjugation_of_real_embedding (i : F →ₐ[ℚ] E) (σ : Emb E)
    (ρ : F →ₐ[ℚ] ℝ) (hρ : ∀ x, σ (i x) = (ρ x : ℂ)) (x : F) :
    TraceForm.cmFieldConjugation E (i x) = i x := by
  apply σ.injective
  change σ (TraceForm.cmFieldConjugation E (i x)) = σ (i x)
  rw [TraceForm.cmFieldConjugation_embedding, hρ]
  simp

private theorem orientation_conjugate (κ : E) (hk : κ ≠ 0)
    (hi : TraceForm.cmFieldConjugation E κ = -κ) (σ : Emb E) :
    decide (0 < (conjugateEmbedding σ κ).im) = !(decide (0 < (σ κ).im)) := by
  have hreal : (σ κ).re = 0 := by
    have h := congrArg (fun z => (σ z).re) hi
    simp [TraceForm.cmFieldConjugation_embedding] at h
    linarith
  have hnz : (σ κ).im ≠ 0 := by
    intro hz
    have he : σ κ = 0 := Complex.ext (by simpa using hreal) (by simpa using hz)
    exact hk (σ.injective (he.trans σ.map_zero.symm))
  have hc : (conjugateEmbedding σ κ).im = -(σ κ).im := by simp [conjugateEmbedding_apply]
  rw [hc]
  rcases lt_or_gt_of_ne hnz with h | h
  · simp [h.not_gt, neg_pos.mpr h]
  · simp [h, (neg_neg_of_pos h).not_gt]

/-- The marked period associated to a prescribed scale of the trace form. -/
theorem markedPeriod_of_quaternion_with_prescribed_scale
    (i : F →ₐ[ℚ] E) (κ : E) (hk : κ ≠ 0) (hi : TraceForm.cmFieldConjugation E κ = -κ)
    (e : Fin 3 ≃ {σ : Emb E // 0 < (σ κ).im})
    (ρ : Fin 3 → F →ₐ[ℚ] ℝ)
    (hρ : ∀ j x, (e j).val (i x) = (ρ j x : ℂ))
    (b : F) (hsplit : 0 < ρ 0 b) (hcompact : ∀ j, j ≠ 0 → ρ j b < 0)
    (v : ℂ × ℂ) (t : F) (ht : t ≠ 0) (hScale : ∀ j, j ≠ 0 → ρ j t < 0)
    (hActive : 0 < ρ 0 t * metric 1 (-ρ 0 b) v) :
    ∃ m : MarkedPeriod E, m.active = (e 0).val ∧ m.vector = v ∧
      m.ξ = κ * i t ∧ m.η = -(i b) * (κ * i t) ∧
      m.orient = fun σ => decide (0 < (σ κ).im) := by
  let ξ := κ * i t
  let η := -(i b) * ξ
  have hr := pure_conjugation_of_real_embedding i (e 0).val (ρ 0) (hρ 0)
  have hξ : TraceForm.cmFieldConjugation E ξ = -ξ := by
    simp [ξ, hi, hr]
  have hη : TraceForm.cmFieldConjugation E η = -η := by
    simp [η, hξ, hr]
  have imξ (j : Fin 3) : ((e j).val ξ).im = ((e j).val κ).im * ρ j t := by
    simp [ξ, hρ, Complex.mul_im, mul_comm]
  have imη (j : Fin 3) : ((e j).val η).im = -(ρ j b) * ((e j).val ξ).im := by
    simp [η, hρ, Complex.mul_im]
  have hξ₀ : ((e 0).val ξ).im ≠ 0 := by
    rw [imξ]
    exact mul_ne_zero (e 0).property.ne' fun h => ht ((ρ 0).injective (h.trans (ρ 0).map_zero.symm))
  have hactive : 0 < metric ((e 0).val ξ).im ((e 0).val η).im v := by
    rw [imη]
    have hfactor : metric ((e 0).val ξ).im (-(ρ 0 b) * ((e 0).val ξ).im) v =
        ((e 0).val ξ).im * metric 1 (-(ρ 0 b)) v := by simp [metric]; ring
    rw [hfactor, imξ, mul_assoc]
    exact mul_pos (e 0).property hActive
  let m : MarkedPeriod E := {
    orient := fun σ => decide (0 < (σ κ).im)
    orient_conjugate := orientation_conjugate κ hk hi
    active := (e 0).val
    active_oriented := decide_eq_true (e 0).property
    vector := v
    ξ := ξ
    η := η
    imag_ξ := hξ
    imag_η := hη
    opposite_signs := by
      rw [imη, ← mul_assoc, mul_comm ((e 0).val ξ).im, mul_assoc]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hsplit) (mul_self_pos.mpr hξ₀)
    positive_line := hactive
    compact_negative := by
      intro σ hσ hne
      have hσ' : 0 < (σ κ).im := of_decide_eq_true hσ
      obtain ⟨j, hj⟩ := e.surjective ⟨σ, hσ'⟩
      have hj' : (e j).val = σ := congrArg Subtype.val hj
      have hj₀ : j ≠ 0 := fun h => hne (h ▸ hj').symm
      rw [← hj', imη]
      have hz : ((e j).val ξ).im < 0 := by
        rw [imξ]
        exact mul_neg_of_pos_of_neg (e j).property (hScale j hj₀)
      exact ⟨hz, mul_neg_of_pos_of_neg (neg_pos.mpr (hcompact j hj₀)) hz⟩ }
  exact ⟨m, rfl, rfl, rfl, rfl, rfl⟩

/-- For a negative active line the original marked construction permits
the fixed scale minus one at all three real embeddings. -/
theorem markedPeriod_of_quaternion_at_negative_one
    (i : F →ₐ[ℚ] E) (κ : E) (hk : κ ≠ 0) (hi : TraceForm.cmFieldConjugation E κ = -κ)
    (e : Fin 3 ≃ {σ : Emb E // 0 < (σ κ).im})
    (ρ : Fin 3 → F →ₐ[ℚ] ℝ) (hρ : ∀ j x, (e j).val (i x) = (ρ j x : ℂ))
    (b : F) (hsplit : 0 < ρ 0 b) (hcompact : ∀ j, j ≠ 0 → ρ j b < 0)
    (v : ℂ × ℂ) (hLine : metric 1 (-ρ 0 b) v < 0) :
    ∃ m : MarkedPeriod E, m.active = (e 0).val ∧ m.vector = v ∧
      m.ξ = κ * i (-1) ∧ m.η = -(i b) * (κ * i (-1)) ∧
      m.orient = fun σ => decide (0 < (σ κ).im) := by
  refine markedPeriod_of_quaternion_with_prescribed_scale i κ hk hi e ρ hρ b hsplit hcompact v
    (-1) (neg_ne_zero.mpr one_ne_zero) (fun j _ => ?_) ?_
  · simp
  · simpa using neg_pos.mpr hLine

/-- Given the three oriented embeddings and quaternion signs, choose a
real-field scale with the prescribed local signs by weak approximation. -/
theorem markedPeriod_of_quaternion_signs_with_orientation
    (i : F →ₐ[ℚ] E) (κ : E) (hk : κ ≠ 0) (hi : TraceForm.cmFieldConjugation E κ = -κ)
    (e : Fin 3 ≃ {σ : Emb E // 0 < (σ κ).im})
    (ρ : Fin 3 → F →ₐ[ℚ] ℝ) (hρinj : Function.Injective ρ)
    (hρ : ∀ j x, (e j).val (i x) = (ρ j x : ℂ))
    (b : F) (hsplit : 0 < ρ 0 b) (hcompact : ∀ j, j ≠ 0 → ρ j b < 0)
    (v : ℂ × ℂ) (hv : metric 1 (-ρ 0 b) v ≠ 0) :
    ∃ (t : F) (m : MarkedPeriod E), t ≠ 0 ∧ m.active = (e 0).val ∧ m.vector = v ∧
      m.ξ = κ * i t ∧ m.η = -(i b) * (κ * i t) ∧
      m.orient = fun σ => decide (0 < (σ κ).im) := by
  let s (j : Fin 3) := if j = 0 then decide (0 < metric 1 (-ρ 0 b) v) else false
  obtain ⟨t, ht, hsign⟩ := Mumford.RealEmbeddings.exists_with_prescribed_signs ρ hρinj s
  have hScale (j : Fin 3) (hj : j ≠ 0) : ρ j t < 0 := by
    simpa [s,hj] using hsign j
  have hActive : 0 < ρ 0 t * metric 1 (-ρ 0 b) v := by
    rcases lt_or_gt_of_ne hv with h | h
    · have hneg : ρ 0 t < 0 := by simpa [s,h.not_gt] using hsign 0
      exact mul_pos_of_neg_of_neg hneg h
    · have hpos : 0 < ρ 0 t := by simpa [s,h] using hsign 0
      exact mul_pos hpos h
  obtain ⟨m,hm,hv,hξ,hη,ho⟩ := markedPeriod_of_quaternion_with_prescribed_scale
    i κ hk hi e ρ hρ b hsplit hcompact v t ht hScale hActive
  exact ⟨t,m,ht,hm,hv,hξ,hη,ho⟩

theorem markedPeriod_of_quaternion_signs
    (i : F →ₐ[ℚ] E) (κ : E) (hk : κ ≠ 0) (hi : TraceForm.cmFieldConjugation E κ = -κ)
    (e : Fin 3 ≃ {σ : Emb E // 0 < (σ κ).im})
    (ρ : Fin 3 → F →ₐ[ℚ] ℝ) (hρinj : Function.Injective ρ)
    (hρ : ∀ j x, (e j).val (i x) = (ρ j x : ℂ))
    (b : F) (hsplit : 0 < ρ 0 b) (hcompact : ∀ j, j ≠ 0 → ρ j b < 0)
    (v : ℂ × ℂ) (hv : metric 1 (-ρ 0 b) v ≠ 0) :
    ∃ (t : F) (m : MarkedPeriod E), t ≠ 0 ∧ m.active = (e 0).val ∧ m.vector = v ∧
      m.ξ = κ * i t ∧ m.η = -(i b) * (κ * i t) := by
  obtain ⟨t, m, ht, hactive, hv', hξ, hη, _⟩ := markedPeriod_of_quaternion_signs_with_orientation
    i κ hk hi e ρ hρinj hρ b hsplit hcompact v hv
  exact ⟨t, m, ht, hactive, hv', hξ, hη⟩

end

#print axioms markedPeriod_of_quaternion_signs
#print axioms markedPeriod_of_quaternion_at_negative_one

end Mumford.QuaternionHodgeStructure
