import MumfordUpstream.QuaternionCMConjugation
import MumfordUpstream.QuadraticCompanionDivisor
import MumfordUpstream.QuaternionPeriodInput

/-! The auxiliary marked period from the field embeddings and the split
real period of the classical quaternion datum. -/

namespace Mumford.QuaternionHodgeStructure

open Module OAI.AlgebraicGeometry.ComplexMultiplication OAI.AlgebraicGeometry.ComplexMultiplication.CM
open EmbeddingHodgeType.CM Mumford.BinaryPeriod Mumford.QuaternionMatrixDescent

noncomputable section

set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {F K E : Type} [Field F] [NumberField F] [Algebra ℚ F] [NumberField.IsTotallyReal F]
  [Field K] [NumberField K] [Algebra ℚ K] [NumberField.IsCMField K]
  [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [Algebra F E] [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ F E]
  [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ]

private theorem isReal_im_zero (l : F →ₐ[ℚ] ℂ) (x : F) : (l x).im = 0 := by
  have h := NumberField.IsTotallyReal.complexEmbedding_isReal l.toRingHom
  have he := RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.mp h) x
  have hi := congrArg Complex.im he
  change -(l x).im = (l x).im at hi
  linarith

private def realEmbedding (l : F →ₐ[ℚ] ℂ) : F →ₐ[ℚ] ℝ where
  toFun x := (l x).re
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp
  map_mul' x y := by simp [Complex.mul_re, isReal_im_zero l x]
  commutes' x := by simp

private theorem realEmbedding_coe (l : F →ₐ[ℚ] ℂ) (x : F) : (realEmbedding l x : ℂ) = l x := by
  apply Complex.ext
  · rfl
  · simpa using (isReal_im_zero l x).symm

private abbrev σ : K →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ K ℂ
private abbrev ιK : K →ₐ[ℚ] E := IsScalarTower.toAlgHom ℚ K E
private abbrev ιF : F →ₐ[ℚ] E := IsScalarTower.toAlgHom ℚ F E

private theorem eq_of_positive_quadratic (hK : finrank ℚ K = 2) (ν : K)
    (hν : 0 < (σ ν).im) (ρ : K →ₐ[ℚ] ℂ) (hρ : 0 < (ρ ν).im) : ρ = σ := by
  classical
  have hne : conjugateEmbedding (σ (K := K)) ≠ σ := by
    intro h
    have hi := congrArg (fun s : K →ₐ[ℚ] ℂ => (s ν).im) h
    change -(σ ν).im = (σ ν).im at hi
    linarith
  have hu : (Finset.univ : Finset (K →ₐ[ℚ] ℂ)) = {σ, conjugateEmbedding σ} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [AlgHom.card, hK, Ne.symm hne]
  have hm : ρ ∈ ({σ, conjugateEmbedding σ} : Finset (K →ₐ[ℚ] ℂ)) := hu ▸ Finset.mem_univ ρ
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h
  · exact h
  · rw [h] at hρ
    change 0 < -(σ ν).im at hρ
    linarith

private def orientedEmbeddings (hK : finrank ℚ K = 2) (ν : K) (hν : 0 < (σ ν).im) :
    (E →ₐ[K] ℂ) ≃ {ψ : Emb E // 0 < (ψ (ιK ν)).im} where
  toFun τ := ⟨τ.restrictScalars ℚ, by
    change 0 < (τ (algebraMap K E ν)).im
    rw [τ.commutes]
    exact hν⟩
  invFun ψ :=
    { __ := ψ.val.toRingHom
      commutes' := fun x => by
        have h := eq_of_positive_quadratic hK ν hν (ψ.val.comp ιK) ψ.property
        exact DFunLike.congr_fun h x }
  left_inv τ := by ext x; rfl
  right_inv ψ := by apply Subtype.ext; ext x; rfl

/-- The field-marked split period fixes the sixfold used in the proof.
The selected scalar is built using weak approximation at the three real
places, and both trace coefficients are fixed by the quaternion form. -/
theorem markedPeriod_of_classical_split_period
    (hK : finrank ℚ K = 2) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (hLabels : ∀ i x, labels i x = τ i (algebraMap F E x))
    (b : F) (active : Fin 3) (hSplit : 0 < (labels active b).re)
    (hCompact : ∀ i, i ≠ active → (labels i b).re < 0)
    (v : ℂ × ℂ) (hPeriod : metric 1 (-(labels active b).re) v ≠ 0) :
    let ε := Mumford.QuadraticCompanion.chosenType hK (σ (K := K))
    let κ := ιK (E := E) ε.imaginaryElement
    ∃ (t : F) (m : MarkedPeriod E), t ≠ 0 ∧ m.active = (τ active).restrictScalars ℚ ∧ m.vector = v ∧
      m.ξ = κ * ιF t ∧ m.η = -(algebraMap F E b * m.ξ) ∧
      ∀ i, m.orient ((τ i).restrictScalars ℚ) = true := by
  let ε := Mumford.QuadraticCompanion.chosenType hK (σ (K := K))
  let ν := ε.imaginaryElement
  let κ := ιK (E := E) ν
  have hν : 0 < (σ ν).im := ε.imaginaryElement_positive σ (by simp [ε, Mumford.QuadraticCompanion.chosenType])
  have hκ₀ : κ ≠ 0 := (map_ne_zero ιK).mpr ε.imaginaryElement_ne_zero
  have hκ : TraceForm.cmFieldConjugation E κ = -κ := by
    have hνc : TraceForm.cmFieldConjugation K ν = -ν := ε.imaginaryElement_conjugate
    change TraceForm.cmFieldConjugation E (algebraMap K E ν) = -(algebraMap K E ν)
    rw [cmConjugation_scalar_into_compositum (τ 0), hνc, map_neg]
  let π : Equiv.Perm (Fin 3) := Equiv.swap 0 active
  have hπ : π 0 = active := Equiv.swap_apply_left _ _
  let orient := π.trans (τ.trans (orientedEmbeddings hK ν hν))
  let ρ (i : Fin 3) := realEmbedding (labels (π i))
  have hρinj : Function.Injective ρ := by
    intro i j h
    apply π.injective
    apply labels.injective
    apply AlgHom.ext
    intro x
    rw [← realEmbedding_coe (labels (π i)), ← realEmbedding_coe (labels (π j))]
    exact congrArg Complex.ofReal (DFunLike.congr_fun h x)
  have hρ (i : Fin 3) (x : F) : (orient i).val (ιF x) = (ρ i x : ℂ) := by
    change τ (π i) (algebraMap F E x) = (realEmbedding (labels (π i)) x : ℂ)
    rw [realEmbedding_coe, hLabels]
  have hR : ρ 0 b = (labels active b).re := by change (labels (π 0) b).re = _; rw [hπ]
  have hC (i : Fin 3) (hi : i ≠ 0) : ρ i b < 0 :=
    hCompact _ (fun h => hi (π.injective (h.trans hπ.symm)))
  obtain ⟨t, m, ht, hm, hv, hξ, hη, ho⟩ := markedPeriod_of_quaternion_signs_with_orientation
    ιF κ hκ₀ hκ orient ρ hρinj hρ b (hR.symm ▸ hSplit) hC v (by rw [hR]; exact hPeriod)
  have hm' : m.active = (τ active).restrictScalars ℚ := by
    rw [hm]
    change (τ (π 0)).restrictScalars ℚ = _
    rw [hπ]
  refine ⟨t, m, ht, hm', hv, hξ, by rw [hη, hξ, neg_mul]; rfl, ?_⟩
  intro j
  rw [ho]
  exact decide_eq_true ((orientedEmbeddings hK ν hν (τ j)).property)

#print axioms markedPeriod_of_classical_split_period

/-- The quaternion parameter itself is the positive-component scale.
The other component uses minus one. -/
theorem markedPeriod_of_classical_split_period_with_two_scales
    (hK : finrank ℚ K = 2) (ν : K) (hν : 0 < (σ ν).im)
    (hνc : TraceForm.cmFieldConjugation K ν = -ν)
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ))
    (hLabels : ∀ i x, labels i x = τ i (algebraMap F E x))
    (b : F) (active : Fin 3) (hSplit : 0 < (labels active b).re)
    (hCompact : ∀ i, i ≠ active → (labels i b).re < 0)
    (v : ℂ × ℂ) (hPeriod : metric 1 (-(labels active b).re) v ≠ 0) :
    ∃ (t : F) (m : MarkedPeriod E), (t = -1 ∨ t = b) ∧
      m.active = (τ active).restrictScalars ℚ ∧ m.vector = v ∧
      m.ξ = ιK ν * ιF t ∧ m.η = -(algebraMap F E b * m.ξ) ∧
      (∀ j, m.orient ((τ j).restrictScalars ℚ) = true) ∧
      ∀ ψ : Emb E, m.orient ψ = true ↔ 0 < (ψ (ιK ν)).im := by
  let κ := ιK (E := E) ν
  have hκ₀ : κ ≠ 0 := (map_ne_zero ιK).mpr (by
    intro h
    simpa [h] using hν)
  have hκ : TraceForm.cmFieldConjugation E κ = -κ := by
    change TraceForm.cmFieldConjugation E (algebraMap K E ν) = -(algebraMap K E ν)
    rw [cmConjugation_scalar_into_compositum (τ 0),hνc,map_neg]
  let π : Equiv.Perm (Fin 3) := Equiv.swap 0 active
  have hπ : π 0 = active := Equiv.swap_apply_left _ _
  let orient := π.trans (τ.trans (orientedEmbeddings hK ν hν))
  let ρ (j : Fin 3) := realEmbedding (labels (π j))
  have hρ (j : Fin 3) (x : F) : (orient j).val (ιF x) = (ρ j x : ℂ) := by
    change τ (π j) (algebraMap F E x) = (realEmbedding (labels (π j)) x : ℂ)
    rw [realEmbedding_coe,hLabels]
  have hR : ρ 0 b = (labels active b).re := by
    change (labels (π 0) b).re = _
    rw [hπ]
  have hs : 0 < ρ 0 b := hR.symm ▸ hSplit
  have hc (j : Fin 3) (hj : j ≠ 0) : ρ j b < 0 :=
    hCompact _ (fun h => hj (π.injective (h.trans hπ.symm)))
  let q := metric 1 (-ρ 0 b) v
  let t : F := if 0 < q then b else -1
  have hb : b ≠ 0 := by
    intro h
    rw [h,map_zero] at hs
    exact lt_irrefl _ hs
  have hq : q ≠ 0 := by simpa only [q,hR] using hPeriod
  have hChoice : t = -1 ∨ t = b := by
    by_cases h : 0 < q
    · exact Or.inr (if_pos h)
    · exact Or.inl (if_neg h)
  have ht : t ≠ 0 := hChoice.elim (fun h => h ▸ neg_ne_zero.mpr one_ne_zero) (fun h => h ▸ hb)
  have hScale (j : Fin 3) (hj : j ≠ 0) : ρ j t < 0 := by
    by_cases h : 0 < q
    · simpa only [t,if_pos h] using hc j hj
    · simp [t,if_neg h]
  have hLine : 0 < ρ 0 t * q := by
    by_cases h : 0 < q
    · simpa only [t,if_pos h] using mul_pos hs h
    · have hn : q < 0 := lt_of_le_of_ne (le_of_not_gt h) hq
      simpa only [t,if_neg h,map_neg,map_one,neg_one_mul] using neg_pos.mpr hn
  obtain ⟨m,hm,hv,hξ,hη,ho⟩ := markedPeriod_of_quaternion_with_prescribed_scale
    ιF κ hκ₀ hκ orient ρ hρ b hs hc v t ht hScale hLine
  have hm' : m.active = (τ active).restrictScalars ℚ := by
    rw [hm]
    change (τ (π 0)).restrictScalars ℚ = _
    rw [hπ]
  refine ⟨t,m,hChoice,hm',hv,hξ,?_,?_,?_⟩
  · rw [hη,hξ,neg_mul]
    rfl
  · intro j
    rw [ho]
    exact decide_eq_true ((orientedEmbeddings hK ν hν (τ j)).property)
  · intro ψ
    rw [ho]
    exact decide_eq_true_iff

#print axioms markedPeriod_of_classical_split_period_with_two_scales

end

end Mumford.QuaternionHodgeStructure
