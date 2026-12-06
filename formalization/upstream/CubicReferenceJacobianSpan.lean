import MumfordUpstream.CubicReferenceJacobianGerm
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! An explicit spanning set of eleven classes in the analytic Jacobian
algebra of the three-variable reference corner. -/

namespace MumfordUpstream.CubicAnalyticJets

open MvPolynomial
open OAI.AlgebraicGeometry.ComplexGroups.HolomorphicAlgebraicity.HolomorphicGerms.Constructions.Germs

noncomputable section

theorem originIdeal_eq_coordinateSpan (n : ℕ) : originIdeal n = Ideal.span (Set.range (coordinate n)) := by
  apply le_antisymm
  · intro f hf
    obtain ⟨g, hg⟩ := exists_sum_coordinates f hf
    rw [hg]
    apply Ideal.sum_mem
    intro i _
    rw [mul_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    simp

/-- Every holomorphic germ has an actual polynomial representative
modulo any prescribed power of the maximal ideal. -/
theorem exists_polynomial_mod_origin_power {n : ℕ} (k : ℕ) (f : OriginGerm n) :
    ∃ P : MvPolynomial (Fin n) ℂ, f - polynomialGerm n P ∈ originIdeal n ^ k := by
  induction k generalizing f with
  | zero => exact ⟨0, by simp [Ideal.one_eq_top]⟩
  | succ k ih =>
      let c := valueHom 0 f
      have h : f - algebraMap ℂ (OriginGerm n) c ∈ originIdeal n := by
        simp [c]
      obtain ⟨g, hg⟩ := exists_sum_coordinates _ h
      choose P hP using fun i : Fin n => ih (g i)
      refine ⟨C c + ∑ i, X i * P i, ?_⟩
      have he : f - polynomialGerm n (C c + ∑ i, X i * P i) =
          ∑ i, coordinate n i * (g i - polynomialGerm n (P i)) := by
        rw [map_add, map_sum, show polynomialGerm n (C c) = algebraMap ℂ (OriginGerm n) c from aeval_C _ _]
        simp_rw [map_mul, show ∀ i : Fin n, polynomialGerm n (X i) = coordinate n i from fun i => aeval_X _ i,
          mul_sub, Finset.sum_sub_distrib]
        rw [← hg]
        ring
      rw [he, pow_succ']
      apply Ideal.sum_mem
      intro i _
      exact Ideal.mul_mem_mul (by simp) (hP i)

private abbrev quotientMap := Ideal.Quotient.mk cornerJacobianIdeal

/-- The polynomial presentation map to the actual analytic Jacobian algebra. -/
def cornerPolynomialMap : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] CornerJacobian :=
  (Ideal.Quotient.mkₐ ℂ cornerJacobianIdeal).comp (polynomialGerm 3)

@[simp] theorem cornerPolynomialMap_X (i : Fin 3) : cornerPolynomialMap (X i) = cornerCoordinate i := by
  change quotientMap (polynomialGerm 3 (X i)) = _
  rw [show polynomialGerm 3 (X i) = coordinate 3 i from aeval_X _ _]
  rfl

private theorem cornerOrigin_image : Ideal.map quotientMap (originIdeal 3) = Ideal.span (Set.range cornerCoordinate) := by
  rw [originIdeal_eq_coordinateSpan, Ideal.map_span]
  congr 1
  ext u
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact Set.mem_range_self i
  · rintro ⟨i, rfl⟩
    exact ⟨_, Set.mem_range_self i, rfl⟩

private theorem cornerOrigin_image_nilpotent : IsNilpotent (Ideal.map quotientMap (originIdeal 3)) := by
  have hr : Set.range cornerCoordinate = ({cornerCoordinate 0} ∪ {cornerCoordinate 1} ∪ {cornerCoordinate 2} : Set CornerJacobian) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · simp only [Set.mem_union, Set.mem_singleton_iff]
      rintro ((rfl | rfl) | rfl)
      · exact Set.mem_range_self 0
      · exact Set.mem_range_self 1
      · exact Set.mem_range_self 2
  let I (i : Fin 3) : Ideal CornerJacobian := Ideal.span {cornerCoordinate i}
  have h (i : Fin 3) : I i ^ 5 = 0 := by
    dsimp only [I]
    rw [Ideal.span_singleton_pow, cornerCoordinate_fifth_power, Ideal.span_singleton_zero, Ideal.zero_eq_bot]
  rw [cornerOrigin_image, hr, Ideal.span_union, Ideal.span_union, ← Ideal.add_eq_sup, ← Ideal.add_eq_sup]
  change IsNilpotent (I 0 + I 1 + I 2)
  have h01 : (I 0 + I 1) ^ 9 = 0 :=
    (Commute.all (I 0) (I 1)).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero (h 0) (h 1) (by decide)
  exact ⟨13, (Commute.all (I 0 + I 1) (I 2)).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero h01 (h 2) (by decide)⟩

theorem cornerPolynomialMap_surjective : Function.Surjective cornerPolynomialMap := by
  intro a
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨k, hk⟩ := cornerOrigin_image_nilpotent
  obtain ⟨P, hP⟩ := exists_polynomial_mod_origin_power k f
  have h := Ideal.mem_map_of_mem quotientMap hP
  rw [Ideal.map_pow, hk, Ideal.zero_eq_bot, Ideal.mem_bot, map_sub, sub_eq_zero] at h
  exact ⟨P, h.symm⟩

abbrev CornerGeneratorIndex := Fin 2 ⊕ (Fin 3 × Fin 3)

/-- The unit, mixed triple, and the first three pure powers at each corner coordinate. -/
def cornerGenerator : CornerGeneratorIndex → CornerJacobian
  | .inl i => if i = 0 then 1 else cornerTriple
  | .inr ij => cornerCoordinate ij.1 ^ (ij.2.val + 1)

private def cornerSpan : Submodule ℂ CornerJacobian := Submodule.span ℂ (Set.range cornerGenerator)

private theorem one_mem_cornerSpan : (1 : CornerJacobian) ∈ cornerSpan := by
  exact Submodule.subset_span ⟨.inl 0, rfl⟩

private theorem triple_mem_cornerSpan : cornerTriple ∈ cornerSpan := by
  exact Submodule.subset_span ⟨.inl 1, rfl⟩

private theorem pure_mem_cornerSpan (i j : Fin 3) : cornerCoordinate i ^ (j.val + 1) ∈ cornerSpan :=
  Submodule.subset_span ⟨.inr (i, j), rfl⟩

theorem cornerCoordinate_fourth_power (i : Fin 3) :
    cornerCoordinate i ^ 4 = (-1 / 4 : ℂ) • cornerTriple := by
  obtain ⟨h₀, h₁, h₂⟩ := cornerJacobian_gradient
  have h : 4 * cornerCoordinate i ^ 4 + cornerTriple = 0 := by
    unfold cornerTriple
    fin_cases i
    · change 4 * cornerCoordinate 0 ^ 4 + _ = 0
      linear_combination cornerCoordinate 0 * h₀
    · change 4 * cornerCoordinate 1 ^ 4 + _ = 0
      linear_combination cornerCoordinate 1 * h₁
    · change 4 * cornerCoordinate 2 ^ 4 + _ = 0
      linear_combination cornerCoordinate 2 * h₂
  have hc : (4 : CornerJacobian) * algebraMap ℂ CornerJacobian (-1 / 4) = -1 := by
    rw [← map_ofNat (algebraMap ℂ CornerJacobian) 4, ← map_mul]
    norm_num
  rw [Algebra.smul_def]
  linear_combination -(algebraMap ℂ CornerJacobian (-1 / 4)) * h + (cornerCoordinate i ^ 4) * hc

private theorem fourth_power_mem_cornerSpan (i : Fin 3) : cornerCoordinate i ^ 4 ∈ cornerSpan := by
  rw [cornerCoordinate_fourth_power]
  exact cornerSpan.smul_mem _ triple_mem_cornerSpan

theorem coordinate_mul_triple_zero (i : Fin 3) : cornerCoordinate i * cornerTriple = 0 := by
  unfold cornerTriple
  fin_cases i
  · change cornerCoordinate 0 * _ = 0
    linear_combination cornerCoordinate 2 * cornerCoordinate_square_mul_of_ne 0 1 (by decide)
  · change cornerCoordinate 1 * _ = 0
    linear_combination cornerCoordinate 2 * cornerCoordinate_square_mul_of_ne 1 0 (by decide)
  · change cornerCoordinate 2 * _ = 0
    linear_combination cornerCoordinate 1 * cornerCoordinate_square_mul_of_ne 2 0 (by decide)

private theorem coordinate_mul_coordinate_mem_cornerSpan (i j : Fin 3) (hij : i ≠ j) :
    cornerCoordinate i * cornerCoordinate j ∈ cornerSpan := by
  obtain ⟨h₀, h₁, h₂⟩ := cornerJacobian_gradient
  have ht (i : Fin 3) : 4 * cornerCoordinate i ^ 3 ∈ cornerSpan := by
    rw [← map_ofNat (algebraMap ℂ CornerJacobian) 4, ← Algebra.smul_def]
    exact cornerSpan.smul_mem (4 : ℂ) (pure_mem_cornerSpan i 2)
  have h (x y : CornerJacobian) (hy : y ∈ cornerSpan) (he : x + y = 0) : x ∈ cornerSpan := by
    rw [eq_neg_of_add_eq_zero_left he]
    exact cornerSpan.neg_mem hy
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h _ _ (ht 2) h₂
  · exact h _ _ (ht 1) h₁
  · rw [mul_comm]
    exact h _ _ (ht 2) h₂
  · exact (hij rfl).elim
  · exact h _ _ (ht 0) h₀
  · rw [mul_comm]
    exact h _ _ (ht 1) h₁
  · rw [mul_comm]
    exact h _ _ (ht 0) h₀
  · exact (hij rfl).elim

private theorem coordinate_mul_generator_mem_cornerSpan (i : Fin 3) (j : CornerGeneratorIndex) :
    cornerCoordinate i * cornerGenerator j ∈ cornerSpan := by
  rcases j with j | ⟨a, b⟩
  · fin_cases j
    · simpa [cornerGenerator] using pure_mem_cornerSpan i 0
    · change cornerCoordinate i * cornerTriple ∈ cornerSpan
      rw [coordinate_mul_triple_zero]
      exact cornerSpan.zero_mem
  · change cornerCoordinate i * cornerCoordinate a ^ (b.val + 1) ∈ cornerSpan
    by_cases h : i = a
    · subst a
      rw [← pow_succ']
      fin_cases b
      · exact pure_mem_cornerSpan i 1
      · exact pure_mem_cornerSpan i 2
      · exact fourth_power_mem_cornerSpan i
    · fin_cases b
      · simpa using coordinate_mul_coordinate_mem_cornerSpan i a h
      · change cornerCoordinate i * cornerCoordinate a ^ 2 ∈ cornerSpan
        have hz := cornerCoordinate_square_mul_of_ne a i (Ne.symm h)
        rw [mul_comm]
        exact hz.symm ▸ cornerSpan.zero_mem
      · change cornerCoordinate i * cornerCoordinate a ^ 3 ∈ cornerSpan
        have hz := cornerCoordinate_square_mul_of_ne a i (Ne.symm h)
        have he : cornerCoordinate i * cornerCoordinate a ^ 3 = 0 := by
          linear_combination cornerCoordinate a * hz
        exact he.symm ▸ cornerSpan.zero_mem

private theorem coordinate_mul_mem_cornerSpan (i : Fin 3) {a : CornerJacobian} (ha : a ∈ cornerSpan) :
    cornerCoordinate i * a ∈ cornerSpan := by
  let L : CornerJacobian →ₗ[ℂ] CornerJacobian :=
    { toFun := (cornerCoordinate i * ·)
      map_add' := fun a b => mul_add _ _ _
      map_smul' := fun c a => by rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]; ring }
  have h : cornerSpan ≤ cornerSpan.comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact coordinate_mul_generator_mem_cornerSpan i j
  exact h ha

/-- The eleven candidate classes span the whole analytic Jacobian algebra. -/
theorem cornerGenerator_span_eq_top : Submodule.span ℂ (Set.range cornerGenerator) = ⊤ := by
  apply top_unique
  intro a ha
  clear ha
  obtain ⟨P, rfl⟩ := cornerPolynomialMap_surjective a
  change cornerPolynomialMap P ∈ cornerSpan
  induction P using MvPolynomial.induction_on with
  | C c =>
      rw [← algebraMap_eq, AlgHom.commutes, ← mul_one (algebraMap ℂ CornerJacobian c), ← Algebra.smul_def]
      exact cornerSpan.smul_mem c one_mem_cornerSpan
  | add P Q hP hQ =>
      rw [map_add]
      exact cornerSpan.add_mem hP hQ
  | mul_X P i hP =>
      rw [map_mul, cornerPolynomialMap_X, mul_comm]
      exact coordinate_mul_mem_cornerSpan i hP

theorem cornerJacobian_finrank_le_eleven : Module.finrank ℂ CornerJacobian ≤ 11 := by
  have h := finrank_le_of_span_eq_top cornerGenerator_span_eq_top
  simpa only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod] using h

#print axioms exists_polynomial_mod_origin_power
#print axioms cornerPolynomialMap_surjective
#print axioms cornerGenerator_span_eq_top
#print axioms cornerJacobian_finrank_le_eleven

end

end MumfordUpstream.CubicAnalyticJets
