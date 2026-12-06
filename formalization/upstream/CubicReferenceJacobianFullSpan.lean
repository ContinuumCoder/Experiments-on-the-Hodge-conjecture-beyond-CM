import MumfordUpstream.CubicReferenceJacobianFive

/-! A spanning family for the full analytic reference Jacobian algebra,
obtained from the corner generators and the three powers of `t`. -/

namespace MumfordUpstream.CubicAnalyticJets

open MvPolynomial

noncomputable section

def referenceParameterClass : FullReferenceJacobian := fullQuotientMap (coordinate 5 referenceT)

private theorem fullReferenceCoordinate_fifth_power (i : Fin 5) : fullQuotientMap (coordinate 5 i) ^ 5 = 0 := by
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => ?_) j) i
  · rw [fullReferenceQuotient_Z_zero]
    simp
  · exact pow_eq_zero_of_le (by decide : 3 ≤ 5) fullReferenceQuotient_T_cube
  · rw [← includeReferenceJacobian_coordinate, ← map_pow, cornerCoordinate_fifth_power, map_zero]

private theorem fullReferenceOrigin_image_nilpotent : IsNilpotent
    (Ideal.map fullQuotientMap.toRingHom (originIdeal 5)) := by
  let r : Fin 5 → FullReferenceJacobian := fun i => fullQuotientMap (coordinate 5 i)
  have hi : Ideal.map fullQuotientMap.toRingHom (originIdeal 5) = Ideal.span (Set.range r) := by
    rw [originIdeal_eq_coordinateSpan, Ideal.map_span]
    congr 1
    ext a
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact Set.mem_range_self i
    · rintro ⟨i, rfl⟩
      exact ⟨_, Set.mem_range_self i, rfl⟩
  let I (i : Fin 5) : Ideal FullReferenceJacobian := Ideal.span {r i}
  have he : Ideal.span (Set.range r) = ∑ i, I i := by
    rw [Ideal.span_range_eq_iSup, Ideal.sum_eq_sup, Finset.sup_univ_eq_iSup]
  rw [hi, he]
  refine Commute.isNilpotent_sum (fun i _ => ?_) (fun i j _ _ => Commute.all (I i) (I j))
  refine ⟨5, ?_⟩
  dsimp only [I, r]
  rw [Ideal.span_singleton_pow, fullReferenceCoordinate_fifth_power, Ideal.span_singleton_zero, Ideal.zero_eq_bot]

/-- Polynomial germs surject onto the full reference Jacobian algebra. -/
def fullReferencePolynomialMap : MvPolynomial (Fin 5) ℂ →ₐ[ℂ] FullReferenceJacobian :=
  fullQuotientMap.comp (polynomialGerm 5)

@[simp] theorem fullReferencePolynomialMap_X (i : Fin 5) :
    fullReferencePolynomialMap (X i) = fullQuotientMap (coordinate 5 i) := by
  change fullQuotientMap (polynomialGerm 5 (X i)) = _
  rw [show polynomialGerm 5 (X i) = coordinate 5 i from aeval_X _ _]

theorem fullReferencePolynomialMap_surjective : Function.Surjective fullReferencePolynomialMap := by
  intro a
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨k, hk⟩ := fullReferenceOrigin_image_nilpotent
  obtain ⟨P, hP⟩ := exists_polynomial_mod_origin_power k f
  have h := Ideal.mem_map_of_mem fullQuotientMap.toRingHom hP
  rw [Ideal.map_pow, hk, Ideal.zero_eq_bot, Ideal.mem_bot, map_sub, sub_eq_zero] at h
  exact ⟨P, h.symm⟩

abbrev FullReferenceIndex := Fin 3 × CornerGeneratorIndex

def fullReferenceGenerator (ij : FullReferenceIndex) : FullReferenceJacobian :=
  referenceParameterClass ^ ij.1.val * includeReferenceJacobian (cornerGenerator ij.2)

private def fullReferenceSpan : Submodule ℂ FullReferenceJacobian :=
  Submodule.span ℂ (Set.range fullReferenceGenerator)

private theorem parameterPow_mul_include_mem (j : Fin 3) (a : CornerJacobian) :
    referenceParameterClass ^ j.val * includeReferenceJacobian a ∈ fullReferenceSpan := by
  have hs : a ∈ Submodule.span ℂ (Set.range cornerGenerator) := by
    rw [cornerGenerator_span_eq_top]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hs
  rw [← hc, map_sum, Finset.mul_sum]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul, Algebra.mul_smul_comm]
  exact fullReferenceSpan.smul_mem _ (Submodule.subset_span ⟨(j, i), rfl⟩)

private theorem fullCoordinate_mul_generator (i : Fin 5) (g : FullReferenceIndex) :
    fullQuotientMap (coordinate 5 i) * fullReferenceGenerator g ∈ fullReferenceSpan := by
  rcases g with ⟨j, s⟩
  refine Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun k => ?_) i) i
  · rw [fullReferenceQuotient_Z_zero, zero_mul]
    exact fullReferenceSpan.zero_mem
  · change referenceParameterClass * (referenceParameterClass ^ j.val * includeReferenceJacobian (cornerGenerator s)) ∈ fullReferenceSpan
    rw [← mul_assoc, ← pow_succ']
    fin_cases j
    · exact parameterPow_mul_include_mem 1 _
    · exact parameterPow_mul_include_mem 2 _
    · change referenceParameterClass ^ 3 * includeReferenceJacobian (cornerGenerator s) ∈ fullReferenceSpan
      have ht : referenceParameterClass ^ 3 = 0 := fullReferenceQuotient_T_cube
      rw [ht, zero_mul]
      exact fullReferenceSpan.zero_mem
  · change fullQuotientMap (coordinate 5 (referenceCornerIndex k)) *
      (referenceParameterClass ^ j.val * includeReferenceJacobian (cornerGenerator s)) ∈ fullReferenceSpan
    rw [← includeReferenceJacobian_coordinate, mul_left_comm, ← map_mul]
    exact parameterPow_mul_include_mem _ _

private theorem fullCoordinate_mul_mem (i : Fin 5) {a : FullReferenceJacobian} (ha : a ∈ fullReferenceSpan) :
    fullQuotientMap (coordinate 5 i) * a ∈ fullReferenceSpan := by
  let L : FullReferenceJacobian →ₗ[ℂ] FullReferenceJacobian :=
    { toFun := (fullQuotientMap (coordinate 5 i) * ·)
      map_add' := fun a b => mul_add _ _ _
      map_smul' := fun c a => by rw [RingHom.id_apply, Algebra.mul_smul_comm] }
  have h : fullReferenceSpan ≤ fullReferenceSpan.comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact fullCoordinate_mul_generator i j
  exact h ha

theorem fullReferenceGenerator_span_eq_top : Submodule.span ℂ (Set.range fullReferenceGenerator) = ⊤ := by
  apply top_unique
  intro a ha
  clear ha
  obtain ⟨P, rfl⟩ := fullReferencePolynomialMap_surjective a
  change fullReferencePolynomialMap P ∈ fullReferenceSpan
  induction P using MvPolynomial.induction_on with
  | C c =>
      have h1 : (1 : FullReferenceJacobian) ∈ fullReferenceSpan := by
        simpa using parameterPow_mul_include_mem 0 1
      rw [← algebraMap_eq, AlgHom.commutes, ← mul_one (algebraMap ℂ FullReferenceJacobian c), ← Algebra.smul_def]
      exact fullReferenceSpan.smul_mem _ h1
  | add P Q hP hQ =>
      rw [map_add]
      exact fullReferenceSpan.add_mem hP hQ
  | mul_X P i hP =>
      rw [map_mul, fullReferencePolynomialMap_X, mul_comm]
      exact fullCoordinate_mul_mem i hP

theorem fullReferenceJacobian_finrank_le_thirtyThree : Module.finrank ℂ FullReferenceJacobian ≤ 33 := by
  simpa only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod] using
    finrank_le_of_span_eq_top fullReferenceGenerator_span_eq_top

#print axioms fullReferencePolynomialMap_surjective
#print axioms fullReferenceGenerator_span_eq_top
#print axioms fullReferenceJacobian_finrank_le_thirtyThree

end

end MumfordUpstream.CubicAnalyticJets
