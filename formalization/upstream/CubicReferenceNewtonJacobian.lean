import MumfordUpstream.CubicReferenceJacobianFullDimension
import MumfordUpstream.CubicAnalyticNewton

/-! The shifted Newton filtration on the analytic Jacobian algebra of
`z² + t⁴ + pqr + p⁴ + q⁴ + r⁴`. We use quarter units for the filtration indices. -/

open MvPolynomial

namespace MumfordUpstream.CubicAnalyticJets

noncomputable section

private def cornerWeight : CornerGeneratorIndex → ℕ
  | .inl i => if i = 0 then 0 else 4
  | .inr ij => ij.2.val + 1

private def cornerNewtonStep (n : ℕ) : Submodule ℂ CornerJacobian :=
  Submodule.span ℂ {g | ∃ i, n ≤ cornerWeight i ∧ cornerGenerator i = g}

private theorem cornerGenerator_mem_step {n : ℕ} {i : CornerGeneratorIndex}
    (h : n ≤ cornerWeight i) : cornerGenerator i ∈ cornerNewtonStep n :=
  Submodule.subset_span ⟨i, h, rfl⟩

private theorem cornerStep_anti : Antitone cornerNewtonStep := by
  intro m n h
  apply Submodule.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  exact cornerGenerator_mem_step (h.trans hi)

private theorem cornerUnit_mem_step : (1 : CornerJacobian) ∈ cornerNewtonStep 0 :=
  cornerGenerator_mem_step (i := .inl 0) (by decide)

private theorem cornerTriple_mem_step : cornerTriple ∈ cornerNewtonStep 4 :=
  cornerGenerator_mem_step (i := .inl 1) (by decide)

private theorem cornerPower_mem_step (i j : Fin 3) :
    cornerCoordinate i ^ (j.val + 1) ∈ cornerNewtonStep (j.val + 1) :=
  cornerGenerator_mem_step (i := .inr (i,j)) le_rfl

private theorem cornerPair_mem_step (i j : Fin 3) (hij : i ≠ j) :
    cornerCoordinate i * cornerCoordinate j ∈ cornerNewtonStep 2 := by
  obtain ⟨hp, hq, hr⟩ := cornerJacobian_gradient
  have h (a : CornerJacobian) (k : Fin 3) (he : a + 4 * cornerCoordinate k ^ 3 = 0) :
      a ∈ cornerNewtonStep 2 := by
    rw [eq_neg_of_add_eq_zero_left he, ← map_ofNat (algebraMap ℂ CornerJacobian) 4,
      ← Algebra.smul_def]
    exact (cornerNewtonStep 2).neg_mem
      ((cornerNewtonStep 2).smul_mem (4 : ℂ) (cornerStep_anti (by decide : 2 ≤ 3)
        (cornerPower_mem_step k 2)))
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h _ 2 hr
  · exact h _ 1 hq
  · rw [mul_comm]
    exact h _ 2 hr
  · exact (hij rfl).elim
  · exact h _ 0 hp
  · rw [mul_comm]
    exact h _ 1 hq
  · rw [mul_comm]
    exact h _ 0 hp
  · exact (hij rfl).elim

private theorem cornerCoordinate_mul_generator_step (i : Fin 3) (j : CornerGeneratorIndex) :
    cornerCoordinate i * cornerGenerator j ∈ cornerNewtonStep (cornerWeight j + 1) := by
  rcases j with j | ⟨a,b⟩
  · fin_cases j
    · simpa [cornerGenerator, cornerWeight] using cornerPower_mem_step i 0
    · change cornerCoordinate i * cornerTriple ∈ cornerNewtonStep 5
      rw [coordinate_mul_triple_zero]
      exact (cornerNewtonStep 5).zero_mem
  · change cornerCoordinate i * cornerCoordinate a ^ (b.val + 1) ∈
      cornerNewtonStep (b.val + 1 + 1)
    by_cases h : i = a
    · subst a
      rw [← pow_succ']
      fin_cases b
      · exact cornerPower_mem_step i 1
      · exact cornerPower_mem_step i 2
      · change cornerCoordinate i ^ 4 ∈ cornerNewtonStep 4
        rw [cornerCoordinate_fourth_power]
        exact (cornerNewtonStep 4).smul_mem _ cornerTriple_mem_step
    · fin_cases b
      · simpa using cornerPair_mem_step i a h
      · change cornerCoordinate i * cornerCoordinate a ^ 2 ∈ cornerNewtonStep 3
        rw [mul_comm, cornerCoordinate_square_mul_of_ne a i (Ne.symm h)]
        exact (cornerNewtonStep 3).zero_mem
      · change cornerCoordinate i * cornerCoordinate a ^ 3 ∈ cornerNewtonStep 4
        have hz := cornerCoordinate_square_mul_of_ne a i (Ne.symm h)
        have he : cornerCoordinate i * cornerCoordinate a ^ 3 = 0 := by
          linear_combination cornerCoordinate a * hz
        rw [he]
        exact (cornerNewtonStep 4).zero_mem

private theorem cornerCoordinate_mul_step (i : Fin 3) {n : ℕ} {g : CornerJacobian}
    (hg : g ∈ cornerNewtonStep n) : cornerCoordinate i * g ∈ cornerNewtonStep (n + 1) := by
  let L : CornerJacobian →ₗ[ℂ] CornerJacobian :=
    { toFun := (cornerCoordinate i * ·)
      map_add' := fun a b => mul_add _ _ _
      map_smul' := fun c a => by rw [RingHom.id_apply, Algebra.mul_smul_comm] }
  have h : cornerNewtonStep n ≤ (cornerNewtonStep (n + 1)).comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    exact cornerStep_anti (Nat.add_le_add_right hj 1) (cornerCoordinate_mul_generator_step i j)
  exact h hg

private theorem cornerCoordinate_pow_mul_step (i : Fin 3) (k : ℕ)
    {n : ℕ} {g : CornerJacobian} (hg : g ∈ cornerNewtonStep n) :
    cornerCoordinate i ^ k * g ∈ cornerNewtonStep (n + k) := by
  induction k with
  | zero => simpa using hg
  | succ k hk =>
      rw [pow_succ', mul_assoc]; exact cornerCoordinate_mul_step i hk

private theorem cornerPowProduct_mem_step (a b c : ℕ) :
    cornerCoordinate 0 ^ a * (cornerCoordinate 1 ^ b * (cornerCoordinate 2 ^ c)) ∈
      cornerNewtonStep (a + b + c + min a (min b c)) := by
  have hbasic : cornerCoordinate 0 ^ a * (cornerCoordinate 1 ^ b * (cornerCoordinate 2 ^ c)) ∈
      cornerNewtonStep (a + b + c) := by
    convert cornerCoordinate_pow_mul_step 0 a (cornerCoordinate_pow_mul_step 1 b
      (cornerCoordinate_pow_mul_step 2 c cornerUnit_mem_step)) using 1 <;>
      simp only [mul_one, zero_add, Nat.add_comm, Nat.add_left_comm]
  by_cases hm : min a (min b c) = 0
  · simpa [hm] using hbasic
  match a, b, c with
  | a + 1, b + 1, c + 1 =>
      have he : cornerCoordinate 0 ^ (a + 1) * (cornerCoordinate 1 ^ (b + 1) *
          cornerCoordinate 2 ^ (c + 1)) =
          cornerCoordinate 0 ^ a * (cornerCoordinate 1 ^ b * (cornerCoordinate 2 ^ c * cornerTriple)) := by
        simp only [cornerTriple, pow_succ]
        ac_rfl
      rw [he]
      rcases a with _ | a
      · rcases b with _ | b
        · rcases c with _ | c
          · simpa using cornerTriple_mem_step
          · rw [pow_succ, mul_assoc, coordinate_mul_triple_zero, mul_zero, mul_zero, mul_zero]
            exact Submodule.zero_mem _
        · simp only [pow_zero, one_mul]
          rw [pow_succ, show cornerCoordinate 1 ^ b * cornerCoordinate 1 *
              (cornerCoordinate 2 ^ c * cornerTriple) = cornerCoordinate 1 ^ b *
              (cornerCoordinate 2 ^ c * (cornerCoordinate 1 * cornerTriple)) by ac_rfl,
            coordinate_mul_triple_zero, mul_zero, mul_zero]
          exact Submodule.zero_mem _
      · rw [pow_succ, show cornerCoordinate 0 ^ a * cornerCoordinate 0 *
            (cornerCoordinate 1 ^ b * (cornerCoordinate 2 ^ c * cornerTriple)) = cornerCoordinate 0 ^ a *
            (cornerCoordinate 1 ^ b * (cornerCoordinate 2 ^ c * (cornerCoordinate 0 * cornerTriple))) by ac_rfl,
          coordinate_mul_triple_zero, mul_zero, mul_zero, mul_zero]
        exact Submodule.zero_mem _
  | 0, _, _ => simp at hm
  | _ + 1, 0, _ => simp at hm
  | _ + 1, _ + 1, 0 => simp at hm

/-- Newton weights of the basis of the full analytic Jacobian algebra. -/
def referenceGeneratorWeight (j : FullReferenceIndex) : ℕ := 7 + j.1.val + cornerWeight j.2

def referenceBasisStep (n : ℕ) : Submodule ℂ FullReferenceJacobian :=
  Submodule.span ℂ {g | ∃ i, n ≤ referenceGeneratorWeight i ∧ fullReferenceGenerator i = g}

private theorem fullGenerator_mem_step {n : ℕ} {j : FullReferenceIndex}
    (h : n ≤ referenceGeneratorWeight j) : fullReferenceGenerator j ∈ referenceBasisStep n :=
  Submodule.subset_span ⟨j, h, rfl⟩

theorem referenceBasisStep_antitone : Antitone referenceBasisStep := by
  intro m n h
  apply Submodule.span_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  exact fullGenerator_mem_step (h.trans hj)

private theorem parameterPow_mul_include_mem_step (j : Fin 3) {n : ℕ} {g : CornerJacobian}
    (hg : g ∈ cornerNewtonStep n) :
    referenceParameterClass ^ j.val * includeReferenceJacobian g ∈ referenceBasisStep (7 + j.val + n) := by
  let L : CornerJacobian →ₗ[ℂ] FullReferenceJacobian :=
    { toFun := fun a => referenceParameterClass ^ j.val * includeReferenceJacobian a
      map_add' := fun a b => by simp [mul_add]
      map_smul' := fun c a => by simp [Algebra.mul_smul_comm] }
  have h : cornerNewtonStep n ≤ (referenceBasisStep (7 + j.val + n)).comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact fullGenerator_mem_step (j := (j,i)) (Nat.add_le_add_left hi _)
  exact h hg

@[simp] private theorem referenceCornerIndex_zero : referenceCornerIndex 0 = 0 := rfl
@[simp] private theorem referenceCornerIndex_one : referenceCornerIndex 1 = 1 := rfl
@[simp] private theorem referenceCornerIndex_two : referenceCornerIndex 2 = 2 := rfl

open Mumford.Cubic in
theorem shiftedQuarterWeight_eq_coordinates (m : Fin 5 →₀ ℕ) (a : Fin 3) :
    shiftedQuarterWeight a m = 7 + m 0 + m 1 + m 2 + m 3 + 2 * m 4 + m (referenceCornerIndex a) := by
  fin_cases a <;>
    simp only [shiftedQuarterWeight, Fin.sum_univ_five, quarterFacetWeight] <;>
    norm_num [Fin.isValue, show referenceZ = (4 : Fin 5) from rfl] <;> omega

private theorem fullReferencePolynomialMap_monomial (m : Fin 5 →₀ ℕ) :
    fullReferencePolynomialMap (monomial m 1) =
      includeReferenceJacobian (cornerCoordinate 0 ^ m 0 *
        (cornerCoordinate 1 ^ m 1 * cornerCoordinate 2 ^ m 2)) *
        referenceParameterClass ^ m 3 * fullQuotientMap (coordinate 5 referenceZ) ^ m 4 := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _
    (fun _ _ => pow_zero _), map_prod, Fin.prod_univ_five]
  simp only [map_pow, fullReferencePolynomialMap_X, map_mul, includeReferenceJacobian_coordinate]
  change _ = _ * (fullQuotientMap (coordinate 5 3)) ^ m 3 * (fullQuotientMap (coordinate 5 4)) ^ m 4
  ac_rfl

open Mumford.Cubic in
private theorem fullReferenceMonomial_mem_step (m : Fin 5 →₀ ℕ) {n : ℕ}
    (hm : ∀ a, n ≤ shiftedQuarterWeight a m) :
    fullReferencePolynomialMap (monomial m 1) ∈ referenceBasisStep n := by
  rw [fullReferencePolynomialMap_monomial]
  by_cases hz : m 4 = 0
  · simp only [hz, pow_zero, mul_one]
    by_cases ht : m 3 < 3
    · have hb := parameterPow_mul_include_mem_step ⟨m 3, ht⟩ (cornerPowProduct_mem_step (m 0) (m 1) (m 2))
      rw [mul_comm]
      apply referenceBasisStep_antitone _ hb
      have h0 := hm 0
      have h1 := hm 1
      have h2 := hm 2
      simp only [shiftedQuarterWeight_eq_coordinates, hz, Nat.mul_zero, Nat.add_zero] at h0 h1 h2
      change n ≤ 7 + m 3 + (m 0 + m 1 + m 2 + min (m 0) (min (m 1) (m 2)))
      change n ≤ 7 + m 0 + m 1 + m 2 + m 3 + m 0 at h0
      change n ≤ 7 + m 0 + m 1 + m 2 + m 3 + m 1 at h1
      change n ≤ 7 + m 0 + m 1 + m 2 + m 3 + m 2 at h2
      omega
    · have hcube : referenceParameterClass ^ 3 = 0 := fullReferenceQuotient_T_cube
      rw [pow_eq_zero_of_le (by omega : 3 ≤ m 3) hcube, mul_zero]
      exact Submodule.zero_mem _
  · rw [fullReferenceQuotient_Z_zero, zero_pow hz, mul_zero]
    exact Submodule.zero_mem _

private def referenceExponents (p q r t z : ℕ) : Fin 5 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![p, q, r, t, z]

@[simp] private theorem referenceExponents_apply (p q r t z : ℕ) (i : Fin 5) :
    referenceExponents p q r t z i = ![p, q, r, t, z] i := by
  exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply ![p, q, r, t, z]) i

open Mumford.Cubic in
private theorem fullGenerator_has_monomial (j : FullReferenceIndex) :
    ∃ m : Fin 5 →₀ ℕ, fullReferencePolynomialMap (monomial m 1) = fullReferenceGenerator j ∧
      ∀ a, referenceGeneratorWeight j ≤ shiftedQuarterWeight a m := by
  rcases j with ⟨j,s | ⟨k,b⟩⟩
  · fin_cases s
    · refine ⟨referenceExponents 0 0 0 j.val 0, ?_, ?_⟩
      · rw [fullReferencePolynomialMap_monomial]
        simp [fullReferenceGenerator, cornerGenerator]
      · intro a
        fin_cases a <;>
          simp [shiftedQuarterWeight_eq_coordinates, referenceGeneratorWeight, cornerWeight]
    · refine ⟨referenceExponents 1 1 1 j.val 0, ?_, ?_⟩
      · rw [fullReferencePolynomialMap_monomial]
        simp [fullReferenceGenerator, cornerGenerator, cornerTriple, mul_assoc]
        ac_rfl
      · intro a
        fin_cases a <;>
          simp [shiftedQuarterWeight_eq_coordinates, referenceGeneratorWeight, cornerWeight] <;>
          omega
  · let e (i : Fin 3) := if i = k then b.val + 1 else 0
    refine ⟨referenceExponents (e 0) (e 1) (e 2) j.val 0, ?_, ?_⟩
    · fin_cases k <;>
        simp [e, fullReferencePolynomialMap_monomial, fullReferenceGenerator, cornerGenerator] <;> ac_rfl
    · intro a
      fin_cases k <;> fin_cases a <;>
        simp [e, shiftedQuarterWeight_eq_coordinates, referenceGeneratorWeight, cornerWeight] <;>
        omega

open Mumford.Cubic in
private theorem multiply_fullReferenceMonomial_mem_step (a : FullReferenceJacobian) (m : Fin 5 →₀ ℕ)
    {n : ℕ} (hm : ∀ i, n ≤ shiftedQuarterWeight i m) :
    a * fullReferencePolynomialMap (monomial m 1) ∈ referenceBasisStep n := by
  obtain ⟨p, rfl⟩ := fullReferencePolynomialMap_surjective a
  rw [← map_mul, p.as_sum, Finset.sum_mul, map_sum]
  apply Submodule.sum_mem
  intro c _
  rw [monomial_mul_monomial]
  have he : monomial (c + m) (p.coeff c * 1) = C (p.coeff c) * monomial (c + m) 1 :=
    C_mul_monomial.symm
  rw [he, map_mul, ← algebraMap_eq, AlgHom.commutes, ← Algebra.smul_def]
  apply (referenceBasisStep n).smul_mem
  apply fullReferenceMonomial_mem_step
  intro i
  apply (hm i).trans
  unfold shiftedQuarterWeight
  apply Finset.sum_le_sum
  intro k _
  simp only [Finsupp.add_apply]
  exact Nat.mul_le_mul_left _ (by omega)

/-- Its image in the actual analytic Jacobian algebra is precisely the span
of the basis classes of at least the given shifted Newton weight. -/
theorem referenceAnalyticNewtonIdeal_image (n : ℕ) :
    (Ideal.map fullQuotientMap.toRingHom (analyticShiftedNewtonIdeal n)).restrictScalars ℂ =
      referenceBasisStep n := by
  classical
  unfold analyticShiftedNewtonIdeal Mumford.Cubic.shiftedNewtonIdeal
  rw [Ideal.map_map, Ideal.map_span]
  change (Ideal.span (fullReferencePolynomialMap '' _)).restrictScalars ℂ = referenceBasisStep n
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ Ideal.span (fullReferencePolynomialMap ''
        {f | ∃ m : Fin 5 →₀ ℕ, (∀ a, n ≤ Mumford.Cubic.shiftedQuarterWeight a m) ∧ f = monomial m 1}) := hx
    have h : ∀ a : FullReferenceJacobian, a * x ∈ referenceBasisStep n := by
      refine Submodule.span_induction
        (p := fun y _ => ∀ a : FullReferenceJacobian, a * y ∈ referenceBasisStep n)
        ?_ ?_ ?_ ?_ hx'
      · intro _ hg a
        obtain ⟨_, ⟨m,hm,rfl⟩, rfl⟩ := hg
        exact multiply_fullReferenceMonomial_mem_step a m hm
      · simp only [mul_zero]; exact fun _ => Submodule.zero_mem _
      · intro x y _ _ hx hy a
        rw [mul_add]
        exact Submodule.add_mem _ (hx a) (hy a)
      · intro a x _ hx b
        change b * (a * x) ∈ referenceBasisStep n
        rw [← mul_assoc]
        exact hx (b * a)
    simpa using h 1
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨m, he, hm⟩ := fullGenerator_has_monomial i
    rw [← he]
    exact Ideal.subset_span ⟨monomial m 1, ⟨m, fun a => hi.trans (hm a), rfl⟩, rfl⟩

theorem finrank_referenceBasisStep (n : ℕ) :
    Module.finrank ℂ (referenceBasisStep n) = Fintype.card {i // n ≤ referenceGeneratorWeight i} := by
  let v : {i // n ≤ referenceGeneratorWeight i} → FullReferenceJacobian := fun i => fullReferenceGenerator i.val
  have hv : LinearIndependent ℂ v := fullReferenceGenerator_linearIndependent.comp _ Subtype.val_injective
  have he : referenceBasisStep n = Submodule.span ℂ (Set.range v) := by
    unfold referenceBasisStep
    apply congrArg (Submodule.span ℂ)
    apply Set.ext
    intro g
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i,hi⟩, rfl⟩
    · rintro ⟨⟨i,hi⟩, rfl⟩
      exact ⟨i,hi,rfl⟩
  rw [he, finrank_span_eq_card hv]

/-- Consecutive quarter indices give the graded pieces of the Newton
filtration on the reference Jacobian quotient. -/
abbrev ReferenceNewtonGradedPiece (n : ℕ) :=
  referenceBasisStep n ⧸ (referenceBasisStep (n + 1)).comap (referenceBasisStep n).subtype

private theorem finrank_referenceGradedPiece_eq_sub (n : ℕ) :
    Module.finrank ℂ (ReferenceNewtonGradedPiece n) =
      Fintype.card {i // n ≤ referenceGeneratorWeight i} -
        Fintype.card {i // n + 1 ≤ referenceGeneratorWeight i} := by
  let V := referenceBasisStep n
  let W := referenceBasisStep (n + 1)
  have hWV : W ≤ V := referenceBasisStep_antitone (Nat.le_succ n)
  haveI : Module.Finite ℂ FullReferenceJacobian := Module.Finite.of_basis
    (Module.Basis.mk fullReferenceGenerator_linearIndependent (by rw [fullReferenceGenerator_span_eq_top]))
  haveI : Module.Finite ℂ V := Module.Finite.of_injective V.subtype V.subtype_injective
  haveI : Module.Free ℂ V := Module.Free.of_divisionRing ℂ V
  have h := ((W.comap V.subtype).finrank_quotient_add_finrank)
  have he : Module.finrank ℂ (W.comap V.subtype) = Module.finrank ℂ W := by
    let e : W.comap V.subtype ≃ₗ[ℂ] W :=
      { toFun := fun x => ⟨x.val.val, x.property⟩
        invFun := fun x => ⟨⟨x.val, hWV x.property⟩, x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.finrank_eq
  change Module.finrank ℂ (ReferenceNewtonGradedPiece n) + _ = Module.finrank ℂ (referenceBasisStep n) at h
  rw [he, show W = referenceBasisStep (n + 1) from rfl, finrank_referenceBasisStep, finrank_referenceBasisStep] at h
  omega

/-- All multiplicities of the shifted Newton filtration, including vanishing
at every other quarter index. -/
theorem finrank_referenceNewtonGradedPiece (n : ℕ) :
    Module.finrank ℂ (ReferenceNewtonGradedPiece n) =
      match n with
      | 7 => 1 | 8 => 4 | 9 => 7 | 10 => 9 | 11 => 7 | 12 => 4 | 13 => 1 | _ => 0 := by
  rw [finrank_referenceGradedPiece_eq_sub]
  by_cases h : n < 14
  · interval_cases n <;> decide
  · have hmax (i : FullReferenceIndex) : referenceGeneratorWeight i ≤ 13 := by
      rcases i with ⟨j,s | ⟨a,b⟩⟩
      · fin_cases s <;> simp [referenceGeneratorWeight, cornerWeight] <;> omega
      · simp [referenceGeneratorWeight, cornerWeight]; omega
    have h0 : IsEmpty {i // n ≤ referenceGeneratorWeight i} :=
      ⟨fun i => by have := hmax i.val; have := i.property; omega⟩
    have h1 : IsEmpty {i // n + 1 ≤ referenceGeneratorWeight i} :=
      ⟨fun i => by have := hmax i.val; have := i.property; omega⟩
    rw [Fintype.card_of_isEmpty, Fintype.card_of_isEmpty]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 14 ≤ n)
    rw [Nat.add_comm 14 k]
    rfl

open Mumford.Cubic in
/-- The independent finite spectrum calculation has the same multiplicities
as the filtration on the actual reference Jacobian algebra. -/
theorem referenceNewtonGradedPiece_eq_spectrum_count (n : ℕ) :
    Module.finrank ℂ (ReferenceNewtonGradedPiece n) = sumSpectrum.count n := by
  rw [finrank_referenceNewtonGradedPiece]
  by_cases hn : n < 14
  · interval_cases n <;> decide
  · have hnot : n ∉ sumSpectrum := by
      intro h
      have hmax := sumSpectrum_multiplicities.2.1 n h
      omega
    rw [List.count_eq_zero.mpr hnot]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 14 ≤ n)
    rw [Nat.add_comm 14 k]
    rfl

#print axioms referenceAnalyticNewtonIdeal_image
#print axioms finrank_referenceNewtonGradedPiece
#print axioms referenceNewtonGradedPiece_eq_spectrum_count

end

end MumfordUpstream.CubicAnalyticJets
