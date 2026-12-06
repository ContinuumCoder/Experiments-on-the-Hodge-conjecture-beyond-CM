import Mumford.HermitianInertia
import MumfordUpstream.QuaternionAuxiliaryHermitianNorm
import MumfordUpstream.CyclicPeriodPrimitiveUnitaryField

/-! The signature of the quaternionic trace Gram matrix at the chosen
quadratic embedding. -/

namespace Mumford.QuaternionHodgeStructure

open Algebra Matrix Module Mumford.Cubic Mumford.CyclicPeriodField
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open scoped Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable (b : CoverType) {E : Type} [Field E] [NumberField E] [Algebra ℚ E]
variable [NumberField.IsCMField E]

private abbrev K := PrimitiveDeckField b

variable [Algebra (K b) E] [IsScalarTower ℚ (K b) E] [FiniteDimensional (K b) E]
variable [Algebra (K b) ℂ] [IsScalarTower ℚ (K b) ℂ]

private def squareEmbeddingIndex : (Fin 3 ⊕ Fin 3) ≃ Fin 6 := finSumFinEquiv

private def selectedCoordinate (τ : Fin 3 ≃ (E →ₐ[K b] ℂ))
    (i : Fin 6) (x : E × E) : ℂ :=
  (squareEmbeddingIndex.symm i).elim (fun j => τ j x.1) (fun j => τ j x.2)

private def selectedCoefficient (m : MarkedPeriod E) (τ : Fin 3 ≃ (E →ₐ[K b] ℂ))
    (i : Fin 6) : ℂ :=
  selectedCoordinate b τ i (m.ξ,m.η)

private theorem pure_imaginary_eq (x : ℂ) (hx : star x = -x) :
    x = (x.im : ℂ) * Complex.I := by
  have hr := congrArg Complex.re hx
  rw [show (star x).re = x.re from Complex.conj_re x,Complex.neg_re] at hr
  have hr₀ : x.re = 0 := by linarith
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hr₀]

private theorem aux_imaginary_coefficient (m : MarkedPeriod E)
    (τ : Fin 3 ≃ (E →ₐ[K b] ℂ)) (i : Fin 6) :
    star (selectedCoefficient b m τ i) = -(selectedCoefficient b m τ i) := by
  unfold selectedCoefficient selectedCoordinate
  rcases h : squareEmbeddingIndex.symm i with j|j
  · exact (TraceForm.cmFieldConjugation_embedding E ((τ j).restrictScalars ℚ) m.ξ).symm.trans
      (by rw [m.imag_ξ,map_neg]; rfl)
  · exact (TraceForm.cmFieldConjugation_embedding E ((τ j).restrictScalars ℚ) m.η).symm.trans
      (by rw [m.imag_η,map_neg]; rfl)

private theorem aux_trace_sum
    (m : MarkedPeriod E) (τ : Fin 3 ≃ (E →ₐ[K b] ℂ)) (x y : E × E) :
    (algebraMap (K b) ℂ) (markedAuxiliaryHermitian b m x y) =
      -(2 * (algebraMap (K b) ℂ) (primitiveDeckImaginary b)) *
        ∑ i, selectedCoefficient b m τ i * star (selectedCoordinate b τ i y) *
          selectedCoordinate b τ i x := by
  unfold markedAuxiliaryHermitian
  rw [map_mul,map_neg,map_mul,map_ofNat,trace_eq_sum_embeddings ℂ,← τ.sum_comp,← squareEmbeddingIndex.sum_comp]
  congr 1
  simp only [map_add]
  rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have h := TraceForm.cmFieldConjugation_embedding E ((τ i).restrictScalars ℚ) y.1
    change τ i (TraceForm.cmFieldConjugation E y.1) = star (τ i y.1) at h
    simp only [selectedCoefficient,selectedCoordinate,Equiv.symm_apply_apply,Sum.elim_inl,
      map_mul,h]
  · apply Finset.sum_congr rfl
    intro i _
    have h := TraceForm.cmFieldConjugation_embedding E ((τ i).restrictScalars ℚ) y.2
    change τ i (TraceForm.cmFieldConjugation E y.2) = star (τ i y.2) at h
    simp only [selectedCoefficient,selectedCoordinate,Equiv.symm_apply_apply,Sum.elim_inr,
      map_mul,h]

private theorem exists_aux_trace_diagonal
    (m : MarkedPeriod E) (τ : Fin 3 ≃ (E →ₐ[K b] ℂ)) (e : Basis (Fin 6) (K b) (E × E))
    (z : ℂ) (hz : IsPrimitiveRoot z b.coverDegree)
    (hσ : algebraMap (K b) ℂ = (primitiveDeckFieldEmbedding b z hz).toRingHom) :
    let G := (algebraMap (K b) ℂ).mapMatrix (markedAuxiliaryHermitianGram b m e)
    ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧ ∃ c : ℝ, 0 < c ∧
      let d (i : Fin 6) := c * (selectedCoefficient b m τ i).im
      let T : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of fun i j => selectedCoordinate b τ i (e j)
      (ε : ℂ) • G = Tᴴ * Matrix.diagonal (fun i => (d i : ℂ)) * T := by
  intro G
  let t := (algebraMap (K b) ℂ) (primitiveDeckImaginary b)
  have htc : star t = -t := by
    change star ((algebraMap (K b) ℂ) _) = -((algebraMap (K b) ℂ) _)
    rw [hσ]
    change star (primitiveDeckFieldEmbedding b z hz (primitiveDeckImaginary b)) = _
    rw [← primitiveDeckFieldEmbedding_star b z hz]
    change (primitiveDeckFieldEmbedding b z hz) (star (primitiveDeckImaginary b)) = _
    rw [show star (primitiveDeckImaginary b) = -primitiveDeckImaginary b from
      primitiveDeckImaginary_conjugation b,map_neg]
    rfl
  have ht : t = (t.im : ℂ) * Complex.I := pure_imaginary_eq t htc
  have ht₀ : t.im ≠ 0 := by
    intro h
    have htt : t = 0 := by rw [ht,h,Complex.ofReal_zero,zero_mul]
    have hθ : primitiveDeckImaginary b = 0 :=
      (algebraMap (K b) ℂ).injective (htt.trans (map_zero _).symm)
    have hSq := primitiveDeckImaginary_sq b
    rw [hθ] at hSq
    cases b <;> norm_num [primitiveDeckImaginarySquare] at hSq
  have hsign : ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧ 0 < 2 * (ε : ℝ) * t.im := by
    rcases lt_or_gt_of_ne ht₀ with hn|hp
    · exact ⟨-1,Or.inr rfl,by push_cast; linarith⟩
    · exact ⟨1,Or.inl rfl,by push_cast; linarith⟩
  obtain ⟨ε,hε,hc⟩ := hsign
  refine ⟨ε,hε,2 * (ε : ℝ) * t.im,hc,?_⟩
  ext i j
  change (ε : ℂ) * (algebraMap (K b) ℂ) (markedAuxiliaryHermitian b m (e j) (e i)) = _
  rw [aux_trace_sum b m τ,← mul_assoc,Finset.mul_sum,mul_assoc,Matrix.mul_apply]
  simp only [Matrix.diagonal_mul]
  apply Finset.sum_congr rfl
  intro k _
  let w := selectedCoefficient b m τ k
  have hW : w = (w.im : ℂ) * Complex.I := pure_imaginary_eq w (aux_imaginary_coefficient b m τ k)
  change (ε : ℂ) * -(2*t) * (w * star (selectedCoordinate b τ k (e i)) * selectedCoordinate b τ k (e j)) =
    star (selectedCoordinate b τ k (e i)) * (((2 * (ε : ℝ) * t.im * w.im : ℝ) : ℂ) * selectedCoordinate b τ k (e j))
  have hprod : (ε : ℂ) * -(2*t) * w = (((2 * (ε : ℝ) * t.im * w.im : ℝ) : ℂ)) := by
    nth_rw 1 [ht,hW]
    push_cast
    linear_combination -(ε : ℂ) * 2 * (t.im : ℂ) * (w.im : ℂ) * Complex.I_sq
  linear_combination (star (selectedCoordinate b τ k (e i)) * selectedCoordinate b τ k (e j)) * hprod

omit [FiniteDimensional (K b) E] in
private theorem active_on_quadratic_embedding (m : MarkedPeriod E)
    (z : ℂ) (hz : IsPrimitiveRoot z b.coverDegree)
    (hσ : algebraMap (K b) ℂ = (primitiveDeckFieldEmbedding b z hz).toRingHom)
    (hOrient : ∀ φ : Emb E, m.orient φ = true ↔
      φ (algebraMap (K b) E (primitiveDeckRoot b)) = z) :
    ∃ f : E →ₐ[K b] ℂ, f.restrictScalars ℚ = m.active := by
  let f := m.active.comp (IsScalarTower.toAlgHom ℚ (K b) E)
  have he : f = primitiveDeckFieldEmbedding b z hz := by
    apply AdjoinRoot.algHom_ext
    change m.active (algebraMap (K b) E (primitiveDeckRoot b)) = _
    rw [primitiveDeckFieldEmbedding_root]
    exact (hOrient _).mp m.active_oriented
  let g : E →ₐ[K b] ℂ :=
    { toRingHom := m.active.toRingHom
      commutes' := fun a => by
        change f a = (algebraMap (K b) ℂ) a
        rw [he,hσ]
        rfl }
  exact ⟨g,rfl⟩

private theorem auxiliary_coefficient_unique_positive (m : MarkedPeriod E)
    (τ : Fin 3 ≃ (E →ₐ[K b] ℂ)) (z : ℂ) (hz : IsPrimitiveRoot z b.coverDegree)
    (hσ : algebraMap (K b) ℂ = (primitiveDeckFieldEmbedding b z hz).toRingHom)
    (hOrient : ∀ φ : Emb E, m.orient φ = true ↔
      φ (algebraMap (K b) E (primitiveDeckRoot b)) = z) :
    ∃ j : Fin 6, 0 < (selectedCoefficient b m τ j).im ∧
      ∀ i : Fin 6, i ≠ j → (selectedCoefficient b m τ i).im < 0 := by
  obtain ⟨f,hf⟩ := active_on_quadratic_embedding b m z hz hσ hOrient
  let a := τ.symm f
  have ha : (τ a).restrictScalars ℚ = m.active := by rw [τ.apply_symm_apply,hf]
  have hEq (j : Fin 3) : (τ j).restrictScalars ℚ = m.active ↔ j = a := by
    rw [← ha]
    constructor
    · intro h
      apply τ.injective
      apply AlgHom.ext
      intro x
      exact DFunLike.congr_fun h x
    · rintro rfl
      rfl
  have hOri (j : Fin 3) : m.orient ((τ j).restrictScalars ℚ) = true := by
    apply (hOrient _).mpr
    change τ j (algebraMap (K b) E (primitiveDeckRoot b)) = z
    rw [AlgHom.commutes,hσ]
    exact primitiveDeckFieldEmbedding_root b z hz
  have hNeg (j : Fin 3) (hj : j ≠ a) : (τ j m.ξ).im < 0 ∧ (τ j m.η).im < 0 :=
    m.compact_negative _ (hOri j) (fun he => hj ((hEq j).mp he))
  have hOpp : (τ a m.ξ).im * (τ a m.η).im < 0 := by
    change (((τ a).restrictScalars ℚ) m.ξ).im * (((τ a).restrictScalars ℚ) m.η).im < 0
    rw [ha]
    exact m.opposite_signs
  rcases mul_neg_iff.mp hOpp with ⟨hξ,hη⟩ | ⟨hξ,hη⟩
  · refine ⟨squareEmbeddingIndex (.inl a),?_,?_⟩
    · simpa only [selectedCoefficient,selectedCoordinate,Equiv.symm_apply_apply,Sum.elim_inl] using hξ
    · intro i hi
      obtain ⟨i,rfl⟩ := squareEmbeddingIndex.surjective i
      rcases i with i|i
      · have hia : i ≠ a := fun he => hi (by rw [he])
        simpa only [selectedCoefficient,selectedCoordinate,Equiv.symm_apply_apply,Sum.elim_inl] using (hNeg i hia).1
      · by_cases he : i = a
        · subst i
          simpa only [selectedCoefficient,selectedCoordinate,Equiv.symm_apply_apply,Sum.elim_inr] using hη
        · simpa only [selectedCoefficient,selectedCoordinate,Equiv.symm_apply_apply,Sum.elim_inr] using (hNeg i he).2
  · refine ⟨squareEmbeddingIndex (.inr a),?_,?_⟩
    · simpa only [selectedCoefficient,selectedCoordinate,Equiv.symm_apply_apply,Sum.elim_inr] using hη
    · intro i hi
      obtain ⟨i,rfl⟩ := squareEmbeddingIndex.surjective i
      rcases i with i|i
      · by_cases he : i = a
        · subst i
          simpa only [selectedCoefficient,selectedCoordinate,Equiv.symm_apply_apply,Sum.elim_inl] using hξ
        · simpa only [selectedCoefficient,selectedCoordinate,Equiv.symm_apply_apply,Sum.elim_inl] using (hNeg i he).1
      · have hia : i ≠ a := fun he => hi (by rw [he])
        simpa only [selectedCoefficient,selectedCoordinate,Equiv.symm_apply_apply,Sum.elim_inr] using (hNeg i hia).2

/-- The marked auxiliary Gram has signature `(1,5)` up to a rational
orientation sign at the oriented imaginary quadratic embedding. -/
theorem exists_markedAuxiliaryGram_definite_subspaces
    (m : MarkedPeriod E) (hE : finrank (K b) E = 3)
    (e : Basis (Fin 6) (K b) (E × E)) (hdet : (markedAuxiliaryHermitianGram b m e).det ≠ 0)
    (z : ℂ) (hz : IsPrimitiveRoot z b.coverDegree)
    (hσ : algebraMap (K b) ℂ = (primitiveDeckFieldEmbedding b z hz).toRingHom)
    (hOrient : ∀ φ : Emb E, m.orient φ = true ↔
      φ (algebraMap (K b) E (primitiveDeckRoot b)) = z) :
    let G := (primitiveDeckFieldEmbedding b z hz).toRingHom.mapMatrix (markedAuxiliaryHermitianGram b m e)
    ∃ ε : ℚ, (ε = 1 ∨ ε = -1) ∧ ((ε : ℂ) • G).IsHermitian ∧
      ∃ Wpos Wneg : Submodule ℂ (Fin 6 → ℂ),
        Module.finrank ℂ Wpos = 1 ∧ Module.finrank ℂ Wneg = 5 ∧
        (∀ x ∈ Wpos, x ≠ 0 → 0 < (star x ⬝ᵥ (((ε : ℂ) • G) *ᵥ x)).re) ∧
        (∀ x ∈ Wneg, x ≠ 0 → (star x ⬝ᵥ (((ε : ℂ) • G) *ᵥ x)).re < 0) := by
  intro G
  let τ : Fin 3 ≃ (E →ₐ[K b] ℂ) := Fintype.equivOfCardEq (by rw [Fintype.card_fin,AlgHom.card,hE])
  obtain ⟨ε,hε,c,hc,hDiag⟩ := exists_aux_trace_diagonal b m τ e z hz hσ
  let d (i : Fin 6) := c * (selectedCoefficient b m τ i).im
  let T : Matrix (Fin 6) (Fin 6) ℂ := Matrix.of fun i j => selectedCoordinate b τ i (e j)
  let D : Matrix (Fin 6) (Fin 6) ℂ := Matrix.diagonal (fun i => (d i : ℂ))
  have hG : (ε : ℂ) • G = Tᴴ * D * T := by simpa only [hσ] using hDiag
  have hε₀ : (ε : ℂ) ≠ 0 := by rcases hε with he|he <;> simp [he]
  have hGd : G.det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero _).mpr hdet
  have hTd : T.det ≠ 0 := by
    intro he
    have hd := congrArg Matrix.det hG
    rw [Matrix.det_smul,Matrix.det_mul,Matrix.det_mul,he,mul_zero] at hd
    exact (mul_ne_zero (pow_ne_zero _ hε₀) hGd) hd
  have hD : D.IsHermitian := Matrix.isHermitian_diagonal_of_self_adjoint _
    (funext fun i => Complex.conj_ofReal (d i))
  have hHerm : ((ε : ℂ) • G).IsHermitian := by
    rw [hG]
    exact Matrix.isHermitian_conjTranspose_mul_mul T hD
  obtain ⟨j,hj,hOther⟩ := auxiliary_coefficient_unique_positive b m τ z hz hσ hOrient
  have hPositive : Finset.univ.filter (fun i => 0 < 1 * d i) = {j} := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,one_mul,Finset.mem_singleton]
    constructor
    · intro hi
      by_contra hne
      exact (not_lt_of_ge (mul_neg_of_pos_of_neg hc (hOther i hne)).le) hi
    · rintro rfl
      exact mul_pos hc hj
  have hNegative : Finset.univ.filter (fun i => 0 < (-1:ℝ) * d i) = Finset.univ.erase j := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,neg_one_mul,neg_pos,Finset.mem_erase,and_true]
    constructor
    · intro hi he
      subst i
      exact (not_lt_of_ge (mul_pos hc hj).le) hi
    · intro hi
      exact mul_neg_of_pos_of_neg hc (hOther i hi)
  obtain ⟨Wpos,hnpos,hpos⟩ := Mumford.complexHermitian_definite_subspace_of_real_diagonal
    ((ε : ℂ) • G) T hTd d 1 hG
  obtain ⟨Wneg,hnneg,hneg⟩ := Mumford.complexHermitian_definite_subspace_of_real_diagonal
    ((ε : ℂ) • G) T hTd d (-1) hG
  rw [hPositive,Finset.card_singleton] at hnpos
  rw [hNegative,Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,Fintype.card_fin] at hnneg
  exact ⟨ε,hε,hHerm,Wpos,Wneg,hnpos,hnneg,by simpa using hpos,by simpa using hneg⟩

#print axioms exists_aux_trace_diagonal
#print axioms exists_markedAuxiliaryGram_definite_subspaces

end

end Mumford.QuaternionHodgeStructure
