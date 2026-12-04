import Mumford.TranscendentalDifferential
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! A pencil has only finitely many critical parameters away from its
base locus. On each irreducible component of the critical incidence,
the universal differential of the parameter is zero. -/

namespace Mumford.PolynomialPencil

open MvPolynomial Set

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private theorem derivation_aeval {ι K L : Type*} [Fintype ι] [Field K] [Field L] [Algebra K L]
    (d : Derivation K L L) (y : ι → L) (P : MvPolynomial ι K) :
    d (aeval y P) = ∑ i, aeval y (pderiv i P) * d (y i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp [hP,hQ,add_mul,Finset.sum_add_distrib]
  | mul_X P j hP =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, pderiv_X, map_add,
      Pi.single_apply, hP, Finset.mul_sum]
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, mul_left_comm (y j)]
    rw [← Finset.mul_sum]
    have h : (∑ i, aeval y (if j = i then 1 else 0 : MvPolynomial ι K) * d (y i)) = d (y j) := by
      simp [apply_ite, ite_mul]
    rw [h]

variable {ι : Type*} [Fintype ι]

private abbrev A (ι : Type*) := MvPolynomial (ι ⊕ Bool) ℂ
private abbrev parameter : A ι := X (.inr false)
private abbrev inverse : A ι := X (.inr true)
private abbrev pull (P : MvPolynomial ι ℂ) : A ι := rename Sum.inl P

private def criticalIdeal (P Q : MvPolynomial ι ℂ) : Ideal (A ι) :=
  Ideal.span ({pull P + parameter * pull Q, inverse * pull Q - 1} ∪
    range (fun i => pull (pderiv i P) + parameter * pull (pderiv i Q)))

private theorem scalar_of_minimalPrime (P Q : MvPolynomial ι ℂ) (I : Ideal (A ι))
    (hI : I ∈ (criticalIdeal P Q).minimalPrimes) :
    ∃ c : ℂ, parameter - C c ∈ I := by
  classical
  let : I.IsPrime := hI.1.1
  have hle : criticalIdeal P Q ≤ I := hI.1.2
  let R := A ι ⧸ I
  let L := FractionRing R
  let f : A ι →ₐ[ℂ] L := (IsScalarTower.toAlgHom ℂ R L).comp (Ideal.Quotient.mkₐ ℂ I)
  let : Algebra.EssFiniteType ℂ L := Algebra.EssFiniteType.comp ℂ R L
  let y (j : ι) := f (X (.inl j))
  let a := f parameter
  have he (r : MvPolynomial ι ℂ) : f (pull r) = aeval y r := by
    let g := f.comp (rename Sum.inl : MvPolynomial ι ℂ →ₐ[ℂ] A ι)
    have he' : g = aeval y := by ext j; simp [g,y]
    exact DFunLike.congr_fun he' r
  have hz (r : A ι) (hr : r ∈ criticalIdeal P Q) : f r = 0 := by
    change algebraMap R L (Ideal.Quotient.mk I r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hle hr),map_zero]
  have hP : aeval y P + a * aeval y Q = 0 := by
    have h := hz _ (Ideal.subset_span (Or.inl (by simp) : pull P + parameter * pull Q ∈ _))
    simpa only [map_add,map_mul,he] using h
  have hQ : aeval y Q ≠ 0 := by
    have h := hz _ (Ideal.subset_span (Or.inl (by simp) : inverse * pull Q - 1 ∈ _))
    rw [map_sub,map_mul,map_one,he,sub_eq_zero] at h
    intro hn
    rw [hn,mul_zero] at h
    exact zero_ne_one h
  have hdx (i : ι) : aeval y (pderiv i P) + a * aeval y (pderiv i Q) = 0 := by
    have h := hz _ (Ideal.subset_span (Or.inr ⟨i,rfl⟩ : pull (pderiv i P) + parameter * pull (pderiv i Q) ∈ _))
    simpa only [map_add,map_mul,he] using h
  have ha : IsAlgebraic ℂ a := by
    by_contra htr
    obtain ⟨d,hd⟩ := Mumford.KaehlerDifferential.exists_derivation_apply_one a htr
    have hf := congrArg d hP
    rw [map_add,Derivation.leibniz,map_zero,derivation_aeval,derivation_aeval,hd] at hf
    simp only [smul_eq_mul,mul_one] at hf
    have hd' : (∑ i, aeval y (pderiv i P) * d (y i)) + a * (∑ i, aeval y (pderiv i Q) * d (y i)) = 0 := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i _
      rw [← mul_assoc,← add_mul,hdx,zero_mul]
    have hsum : ((∑ i, aeval y (pderiv i P) * d (y i)) +
        a * (∑ i, aeval y (pderiv i Q) * d (y i))) + aeval y Q = 0 := by
      rw [add_assoc]
      exact hf
    rw [hd',zero_add] at hsum
    exact hQ hsum
  have hmin := IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible ha.isIntegral)
  let c : ℂ := -(minpoly ℂ a).coeff 0
  have ha' : a = algebraMap ℂ L c := by
    have h := minpoly.aeval ℂ a
    rw [Polynomial.eq_X_add_C_of_degree_eq_one hmin, minpoly.monic ha.isIntegral, Polynomial.C_1, one_mul,
      Polynomial.aeval_add, Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at h
    exact h.trans ((algebraMap ℂ L).map_neg _).symm
  refine ⟨c,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  apply IsFractionRing.injective R L
  rw [map_zero]
  change f (parameter - C c) = 0
  have hC : f (C c) = algebraMap ℂ L c := f.commutes c
  rw [map_sub,hC]
  exact sub_eq_zero.mpr ha'

/-- The parameters of singular points of `P + cQ` where `Q` is nonzero
form a finite set over the complex numbers. -/
theorem finite_criticalParameters (P Q : MvPolynomial ι ℂ) :
    {c : ℂ | ∃ y : ι → ℂ, eval y Q ≠ 0 ∧ eval y (P + C c * Q) = 0 ∧
      ∀ i, eval y (pderiv i (P + C c * Q)) = 0}.Finite := by
  classical
  let J := criticalIdeal P Q
  let f (p : J.minimalPrimes) := (scalar_of_minimalPrime P Q p.val p.property).choose
  let : Finite ↥J.minimalPrimes := J.finite_minimalPrimes_of_isNoetherianRing
  have hfin : (range f).Finite := finite_range f
  apply hfin.subset
  rintro c ⟨y,hQ,hP,hD⟩
  let y' : ι ⊕ Bool → ℂ := Sum.elim y (fun b => if b then (eval y Q)⁻¹ else c)
  let I := RingHom.ker (eval y')
  let : I.IsPrime := RingHom.ker_isPrime _
  have hJI : J ≤ I := by
    apply Ideal.span_le.mpr
    intro r hr
    change r ∈ RingHom.ker (eval y')
    rw [RingHom.mem_ker]
    rcases hr with hr | hr
    · simp only [mem_insert_iff, mem_singleton_iff] at hr
      rcases hr with rfl | rfl
      · simpa [eval_rename,y',Function.comp_def] using hP
      · simp [eval_rename,y',Function.comp_def,hQ]
    · obtain ⟨i,rfl⟩ := hr
      simpa [eval_rename,y',Function.comp_def,pderiv_C_mul] using hD i
  obtain ⟨p,hp,hpI⟩ := Ideal.exists_minimalPrimes_le hJI
  refine ⟨⟨p,hp⟩,?_⟩
  have he : parameter (ι := ι) - C (f ⟨p,hp⟩) ∈ I := hpI (scalar_of_minimalPrime P Q p hp).choose_spec
  have he₀ := RingHom.mem_ker.mp he
  simp [y',sub_eq_zero] at he₀
  exact he₀.symm

#print axioms finite_criticalParameters

end

end Mumford.PolynomialPencil
