import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic

/-! # Commutant of the split tensor of three standard representations (§5.2)

The two elementary unipotents in each factor act as the identity plus a
matrix unit on a single label. Their commutant is the scalar algebra.
-/

namespace Mumford.SplitStandardCommutant

abbrev Index := Fin 3 → Fin 2

section Split

variable {K : Type*} [Field K]

/-- The matrix unit in a single standard factor, in the tensor product basis. -/
def bitMatrixUnit (i : Fin 3) (target source : Fin 2) : Module.End K (Index → K) where
  toFun v b := if b i = target then v (Function.update b i source) else 0
  map_add' v w := by
    funext b
    by_cases hb : b i = target <;> simp [hb]
  map_smul' c v := by
    funext b
    by_cases hb : b i = target <;> simp [hb]

theorem bitMatrixUnit_apply (i : Fin 3) (target source : Fin 2) (v : Index → K) (b : Index) :
    bitMatrixUnit i target source v b = if b i = target then v (Function.update b i source) else 0 :=
  rfl

/-- The action of an element of `SL₂` on one of the three standard factors. -/
def labelAction (i : Fin 3) (A : Matrix.SpecialLinearGroup (Fin 2) K) :
    Module.End K (Index → K) where
  toFun v b := ∑ j, (A : Matrix (Fin 2) (Fin 2) K) (b i) j * v (Function.update b i j)
  map_add' v w := by
    funext b
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext b
    simp [mul_add, mul_left_comm]

theorem labelAction_apply (i : Fin 3) (A : Matrix.SpecialLinearGroup (Fin 2) K)
    (v : Index → K) (b : Index) :
    labelAction i A v b = ∑ j, (A : Matrix (Fin 2) (Fin 2) K) (b i) j * v (Function.update b i j) :=
  rfl

/-- Each coordinate action is a representation of its special linear factor. -/
def labelRepresentation (i : Fin 3) : Matrix.SpecialLinearGroup (Fin 2) K →*
    Module.End K (Index → K) where
  toFun := labelAction i
  map_one' := by
    apply LinearMap.ext
    intro v
    funext b
    change labelAction i 1 v b = v b
    rw [labelAction_apply, Matrix.SpecialLinearGroup.coe_one, Finset.sum_eq_single (b i)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  map_mul' A B := by
    apply LinearMap.ext
    intro v
    funext b
    simp only [Module.End.mul_apply, labelAction_apply, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two, Function.update_self, Function.update_idem]
    ring

/-- Distinct standard factors act on independent labels. -/
theorem labelActions_commute {i j : Fin 3} (hij : i ≠ j)
    (A B : Matrix.SpecialLinearGroup (Fin 2) K) : Commute (labelAction i A) (labelAction j B) := by
  change labelAction i A * labelAction j B = labelAction j B * labelAction i A
  apply LinearMap.ext
  intro v
  funext b
  simp only [Module.End.mul_apply, labelAction_apply, Fin.sum_univ_two,
    Function.update_of_ne hij, Function.update_of_ne hij.symm, Function.update_comm hij]
  ring

/-- The coordinate formula agrees with the native special-linear transvection. -/
theorem labelAction_transvection (i : Fin 3) {p q : Fin 2} (hpq : p ≠ q) :
    labelAction i (Matrix.SpecialLinearGroup.transvection hpq (1 : K)) =
      1 + bitMatrixUnit i p q := by
  apply LinearMap.ext
  intro v
  funext b
  change (∑ j, ((Matrix.SpecialLinearGroup.transvection hpq (1 : K)) :
      Matrix (Fin 2) (Fin 2) K) (b i) j * v (Function.update b i j)) =
    v b + bitMatrixUnit i p q v b
  simp only [Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_apply, add_mul,
    Finset.sum_add_distrib]
  have hId : (∑ j, (1 : Matrix (Fin 2) (Fin 2) K) (b i) j * v (Function.update b i j)) = v b := by
    rw [Finset.sum_eq_single (b i)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  rw [hId, bitMatrixUnit_apply]
  congr 1
  by_cases hb : b i = p
  · rw [ite_eq_left hb, Finset.sum_eq_single q]
    · simp [hb]
    · intro j _ hj
      simp [hb, Ne.symm hj]
    · simp
  · simp [hb, Ne.symm hb]

private theorem bitMatrixUnit_comp (i : Fin 3) (p q r : Fin 2) :
    (bitMatrixUnit i p q : Module.End K (Index → K)) * bitMatrixUnit i q r =
      bitMatrixUnit i p r := by
  apply LinearMap.ext
  intro v
  funext b
  rw [Module.End.mul_apply, bitMatrixUnit_apply]
  by_cases hb : b i = p <;> simp [bitMatrixUnit_apply, hb]

private theorem bitMatrixUnit_single (i : Fin 3) (target source : Fin 2) (a : Index)
    (ha : a i = source) :
    bitMatrixUnit i target source (Pi.single a (1 : K)) =
      Pi.single (Function.update a i target) 1 := by
  funext b
  rw [bitMatrixUnit_apply]
  by_cases hb : b i = target
  · have hiff : Function.update b i source = a ↔ b = Function.update a i target := by
      constructor
      · intro he
        funext j
        by_cases hji : j = i
        · subst j
          simpa using hb
        · simpa [Function.update_of_ne hji] using congrFun he j
      · intro he
        funext j
        by_cases hji : j = i
        · subst j
          simpa using ha.symm
        · simpa [Function.update_of_ne hji] using congrFun he j
    simp [hb, Pi.single_apply, hiff]
  · have hne : b ≠ Function.update a i target := by
      intro h
      apply hb
      simpa using congrFun h i
    simp [hb, hne]

private theorem commute_bitMatrixUnit_from_unipotents (T : Module.End K (Index → K))
    (h : ∀ i p q, p ≠ q → Commute T (1 + bitMatrixUnit i p q)) (i : Fin 3) (p q : Fin 2) :
    Commute T (bitMatrixUnit i p q) := by
  have off (p q : Fin 2) (hpq : p ≠ q) : Commute T (bitMatrixUnit i p q) := by
    have he := (h i p q hpq).eq
    change T * bitMatrixUnit i p q = bitMatrixUnit i p q * T
    simpa [mul_add, add_mul] using he
  by_cases hpq : p = q
  · subst q
    let r : Fin 2 := p + 1
    have hpr : p ≠ r := by
      fin_cases p <;> decide
    simpa only [bitMatrixUnit_comp] using (off p r hpr).mul_right (off r p hpr.symm)
  · exact off p q hpq

/-- Commuting with the two standard unipotents on each label forces scalar multiplication. -/
theorem commute_unipotents_eq_scalar (T : Module.End K (Index → K))
    (h : ∀ (i : Fin 3) (p q : Fin 2), p ≠ q → Commute T (1 + bitMatrixUnit i p q)) :
    ∃ c : K, T = c • 1 := by
  classical
  let d (a : Index) := T (Pi.single a 1) a
  have hcomm := commute_bitMatrixUnit_from_unipotents T h
  have hdiag (a : Index) : T (Pi.single a 1) = d a • Pi.single a 1 := by
    funext b
    by_cases hab : a = b
    · subst b
      simp [d]
    · obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
        by_contra! hcontra
        exact hab (funext hcontra)
      have hv := LinearMap.congr_fun (hcomm i (a i) (a i)).eq (Pi.single a 1)
      simp only [Module.End.mul_apply] at hv
      rw [bitMatrixUnit_single i (a i) (a i) a rfl, Function.update_eq_self] at hv
      have hvb := congrFun hv b
      simpa [bitMatrixUnit_apply, hi.symm, Pi.single_apply, Ne.symm hab] using hvb
  have hupdate (a : Index) (i : Fin 3) (p : Fin 2) : d (Function.update a i p) = d a := by
    have hv := LinearMap.congr_fun (hcomm i p (a i)).eq (Pi.single a 1)
    simp only [Module.End.mul_apply] at hv
    rw [bitMatrixUnit_single i p (a i) a rfl, hdiag, hdiag, map_smul,
      bitMatrixUnit_single i p (a i) a rfl] at hv
    simpa using congrFun hv (Function.update a i p)
  have hconst (a : Index) : d a = d 0 := by
    have he : Function.update (Function.update (Function.update a 0 0) 1 0) 2 0 = 0 := by
      funext i
      fin_cases i <;> simp [Function.update]
    rw [← he, hupdate, hupdate, hupdate]
  refine ⟨d 0, ?_⟩
  apply (Pi.basisFun K Index).ext
  intro a
  simp [hdiag, hconst]

/-- The centralizer of the three actual `SL₂` actions in the standard tensor model. -/
theorem commute_labelActions_eq_scalar (T : Module.End K (Index → K))
    (h : ∀ (i : Fin 3) (A : Matrix.SpecialLinearGroup (Fin 2) K), Commute T (labelAction i A)) :
    ∃ c : K, T = c • 1 := by
  apply commute_unipotents_eq_scalar T
  intro i p q hpq
  rw [← labelAction_transvection i hpq]
  exact h i _

end Split

/-- A scalar matrix after extension of scalars was already a rational scalar matrix. -/
theorem rational_scalar_of_split_scalar {E ι : Type*} [Field E] [Algebra ℚ E]
    [DecidableEq ι] [Nonempty ι] (M : Matrix ι ι ℚ) (c : E)
    (h : M.map (algebraMap ℚ E) = c • 1) : ∃ q : ℚ, M = q • 1 := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hc : algebraMap ℚ E (M i i) = c := by
    simpa using congrFun (congrFun h i) i
  refine ⟨M i i, ?_⟩
  ext j k
  apply (algebraMap ℚ E).injective
  have hjk := congrFun (congrFun h j) k
  by_cases he : j = k <;> simpa [Matrix.one_apply, hc, he] using hjk

/-- Scalar descent after a change from the rational basis to a split tensor basis. -/
theorem rational_scalar_of_commuting_with_split_labels {E : Type*} [Field E] [Algebra ℚ E]
    (M : Matrix Index Index ℚ)
    (identify : Module.End E (Index → E) ≃ₐ[E] Module.End E (Index → E))
    (h : ∀ (i : Fin 3) (A : Matrix.SpecialLinearGroup (Fin 2) E),
      Commute (identify (Matrix.toLinAlgEquiv' (M.map (algebraMap ℚ E)))) (labelAction i A)) :
    ∃ q : ℚ, M = q • 1 := by
  obtain ⟨c, hc⟩ := commute_labelActions_eq_scalar _ h
  let g := (Matrix.toLinAlgEquiv' : Matrix Index Index E ≃ₐ[E] _).trans identify
  apply rational_scalar_of_split_scalar M c
  apply g.injective
  exact hc.trans (by simp [g])

/-- Rational Schur's lemma once the commutant extends to the three split actions. -/
theorem rational_centralizer_eq_bot_of_split_labels {E : Type*} [Field E] [Algebra ℚ E]
    (S : Set (Module.End ℚ (Index → ℚ)))
    (identify : Module.End E (Index → E) ≃ₐ[E] Module.End E (Index → E))
    (hcompare : ∀ T ∈ Subalgebra.centralizer ℚ S,
      ∀ (i : Fin 3) (A : Matrix.SpecialLinearGroup (Fin 2) E),
        Commute (identify (Matrix.toLinAlgEquiv'
          ((LinearMap.toMatrixAlgEquiv' T).map (algebraMap ℚ E)))) (labelAction i A)) :
    Subalgebra.centralizer ℚ S = ⊥ := by
  apply eq_bot_iff.mpr
  intro T hT
  obtain ⟨q, hq⟩ := rational_scalar_of_commuting_with_split_labels
    (LinearMap.toMatrixAlgEquiv' T) identify (hcompare T hT)
  have he : T = q • 1 := by
    apply LinearMap.toMatrixAlgEquiv'.injective
    simpa using hq
  rw [he]
  exact Algebra.mem_bot.mpr ⟨q, by simp [Algebra.smul_def]⟩

#print axioms commute_unipotents_eq_scalar
#print axioms labelRepresentation
#print axioms labelActions_commute
#print axioms commute_labelActions_eq_scalar
#print axioms rational_scalar_of_split_scalar
#print axioms rational_scalar_of_commuting_with_split_labels
#print axioms rational_centralizer_eq_bot_of_split_labels

end Mumford.SplitStandardCommutant
