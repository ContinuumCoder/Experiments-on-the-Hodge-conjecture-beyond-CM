import MumfordUpstream.CubicAlgebraicAnalyticEquations
import MumfordUpstream.CubicAlgebraicDivisorCharts
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Irreducibility of the homogeneous cubic at the explicit witness. -/

namespace MumfordUpstream.CubicWitnessIrreducible

open Mumford.CubicDivisorTransition
open CubicAlgebraicAmbient CubicAlgebraicEquations CubicAlgebraicAnalyticEquations CubicAlgebraicDivisorCharts
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private theorem natDegree_quadratic {R : Type*} [CommRing R] {a : R} (ha : a ≠ 0) (c : R) :
    (Polynomial.C a * Polynomial.X^2 + Polynomial.C c).natDegree = 2 := by
  have hd : (Polynomial.C a * Polynomial.X^2).natDegree = 2 := by simp [ha]
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp [hd]),hd]

private theorem irreducible_reverse_imp {R : Type*} [CommRing R] [IsDomain R]
    {f : R[X]} (hf : f.coeff 0 ≠ 0) (h : Irreducible f.reverse) : Irreducible f := by
  have unit_reverse {g : R[X]} (hg : IsUnit g) : IsUnit g.reverse := by
    obtain ⟨a,ha,rfl⟩ := Polynomial.isUnit_iff.mp hg
    simpa using IsUnit.map Polynomial.C ha
  have unit_of_reverse {g : R[X]} (hc : g.coeff 0 ≠ 0) (hg : IsUnit g.reverse) : IsUnit g := by
    have ht : g.natTrailingDegree = 0 := Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hc)
    have hd := Polynomial.natDegree_eq_reverse_natDegree_add_natTrailingDegree g
    have hgd : g.natDegree = 0 := by
      rwa [ht, add_zero, Polynomial.natDegree_eq_zero_of_isUnit hg] at hd
    obtain ⟨a,rfl⟩ := Polynomial.natDegree_eq_zero.mp hgd
    simpa using hg
  refine ⟨fun hu => h.not_isUnit (unit_reverse hu),?_⟩
  intro a b hab
  have h₀ : a.coeff 0 * b.coeff 0 ≠ 0 := by
    simpa only [hab,Polynomial.mul_coeff_zero] using hf
  have hr : f.reverse = a.reverse * b.reverse := by rw [hab,Polynomial.reverse_mul_of_domain]
  exact (h.isUnit_or_isUnit hr).imp
    (unit_of_reverse (left_ne_zero_of_mul h₀)) (unit_of_reverse (right_ne_zero_of_mul h₀))

/-- A quadratic whose leading coefficient is prime and whose constant
coefficient is prime to it is irreducible, provided the middle coefficient vanishes. -/
theorem irreducible_prime_mul_X_sq_add_constant {R : Type*} [CommRing R] [IsDomain R]
    {e q : R} (he : Prime e) (hq : ¬ e ∣ q) :
    Irreducible (Polynomial.C e * Polynomial.X ^ 2 + Polynomial.C q : R[X]) := by
  let P : Ideal R := Ideal.span {e}
  let f : R[X] := Polynomial.C e * Polynomial.X ^ 2 + Polynomial.C q
  let g : R[X] := Polynomial.C q * Polynomial.X ^ 2 + Polynomial.C e
  have hq₀ : q ≠ 0 := fun h => hq (h ▸ dvd_zero e)
  have hdeg : f.natDegree = 2 := natDegree_quadratic he.ne_zero q
  have hgdeg : g.natDegree = 2 := natDegree_quadratic hq₀ e
  have hg₀ : g.coeff 0 = e := by simp [g,Polynomial.coeff_X_pow]
  have hg₂ : g.coeff 2 = q := by simp [g,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
  have hgLead : g.leadingCoeff = q := by rw [Polynomial.leadingCoeff,hgdeg,hg₂]
  have hprim : g.IsPrimitive := by
    apply Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro a ha
    have hd := (Polynomial.C_dvd_iff_dvd_coeff a g).mp ha
    have hde : a ∣ e := hg₀ ▸ hd 0
    have hdq : a ∣ q := hg₂ ▸ hd 2
    obtain ⟨b,hb⟩ := hde
    rcases he.irreducible.isUnit_or_isUnit hb with h | h
    · exact h
    · have h' : e ∣ a := by
        obtain ⟨u,hu⟩ := h
        exact ⟨↑u⁻¹,by rw [hb,← hu,mul_assoc,Units.mul_inv,mul_one]⟩
      exact False.elim (hq (h'.trans hdq))
  have hp : P.IsPrime := (Ideal.span_singleton_prime he.ne_zero).mpr he
  have hd : g.degree = 2 := Polynomial.degree_eq_natDegree (fun h => hq₀ (by simpa [h] using hg₂.symm)) |>.trans (by simp [hgdeg])
  have hlo : g.leadingCoeff ∉ P := by rw [hgLead]; exact (Ideal.mem_span_singleton.not.mpr hq)
  have hbelow (n : ℕ) (hn : (n : WithBot ℕ) < g.degree) : g.coeff n ∈ P := by
    rw [hd] at hn
    have hn' : n < 2 := WithBot.coe_lt_coe.mp hn
    interval_cases n
    · rw [hg₀]
      exact Ideal.subset_span (by simp)
    · simp [g,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
  have hsq : g.coeff 0 ∉ P ^ 2 := by
    rw [hg₀,show P ^ 2 = Ideal.span {e^2} from Ideal.span_singleton_pow e 2,Ideal.mem_span_singleton]
    rintro ⟨a,ha⟩
    have hc : 1 = e * a := by
      apply mul_left_cancel₀ he.ne_zero
      simpa only [mul_one,pow_two,mul_assoc] using ha
    exact he.not_isUnit ⟨⟨e,a,hc.symm,(mul_comm a e).trans hc.symm⟩,rfl⟩
  have hirr := Polynomial.irreducible_of_eisenstein_criterion hp hlo hbelow (by rw [hd]; decide) hsq hprim
  have hr : f.reverse = g := by
    change Polynomial.reflect f.natDegree f = g
    rw [hdeg]
    simp [f,g,Polynomial.revAt_le,add_comm]
  exact irreducible_reverse_imp (by simpa [f,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]) (hr.symm ▸ hirr)

#print axioms irreducible_prime_mul_X_sq_add_constant

private abbrev R := MvPolynomial (Fin 4) chartBase
private abbrev S := MvPolynomial (Fin 5) chartBase

private def splitLast : S ≃ₐ[chartBase] R[X] :=
  (MvPolynomial.renameEquiv chartBase (finRotate 5)).trans (MvPolynomial.finSuccEquiv chartBase 4)

private theorem splitLast_last :
    splitLast (MvPolynomial.X (Fin.last 4)) = Polynomial.X := by
  simp only [splitLast,AlgEquiv.trans_apply,MvPolynomial.renameEquiv_apply,MvPolynomial.rename_X,
    finRotate_last,MvPolynomial.finSuccEquiv_X_zero]

private theorem splitLast_castSucc (i : Fin 4) :
    splitLast (MvPolynomial.X i.castSucc) = Polynomial.C (MvPolynomial.X i) := by
  have hi : finRotate 5 i.castSucc = i.succ := by
    ext
    rw [finRotate_of_lt (by simp)]
    rfl
  simp only [splitLast,AlgEquiv.trans_apply,MvPolynomial.renameEquiv_apply,MvPolynomial.rename_X,
    hi,MvPolynomial.finSuccEquiv_X_succ]

private abbrev constantCoefficients (A : CubicCoefficients ℂ) : CubicCoefficients R :=
  A.map (MvPolynomial.C.comp Polynomial.C)

private def constantTerm (A : CubicCoefficients ℂ) (b : Bool) : R :=
  let a := constantCoefficients A
  let h := MvPolynomial.C (Polynomial.X : chartBase)
  if b then infinityEquation a h (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) 0
  else finiteEquation a h (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3) 0

private theorem splitLast_cubicChartForm (A : CubicCoefficients ℂ) (b : Bool) :
    splitLast (cubicChartForm A b : S) =
      Polynomial.C (MvPolynomial.X 0 : R) * Polynomial.X^2 + Polynomial.C (constantTerm A b) := by
  let a : CubicCoefficients S := A.map (MvPolynomial.C.comp Polynomial.C)
  let F : S →+* R[X] := splitLast.toRingEquiv.toRingHom
  have hC (z : chartBase) : F (MvPolynomial.C z) = Polynomial.C (MvPolynomial.C z : R) :=
    splitLast.commutes z
  have ha : a.map F = (constantCoefficients A).map Polynomial.C := by
    simp only [a,constantCoefficients,CubicCoefficients.map,LinearCoefficients.map,RingHom.comp_apply,hC]
  have h₀ : F (MvPolynomial.X (0 : Fin 5)) = Polynomial.C (MvPolynomial.X 0 : R) :=
    splitLast_castSucc 0
  have h₁ : F (MvPolynomial.X (1 : Fin 5)) = Polynomial.C (MvPolynomial.X 1 : R) :=
    splitLast_castSucc 1
  have h₂ : F (MvPolynomial.X (2 : Fin 5)) = Polynomial.C (MvPolynomial.X 2 : R) :=
    splitLast_castSucc 2
  have h₃ : F (MvPolynomial.X (3 : Fin 5)) = Polynomial.C (MvPolynomial.X 3 : R) :=
    splitLast_castSucc 3
  have h₄ : F (MvPolynomial.X (4 : Fin 5)) = Polynomial.X := splitLast_last
  cases b
  · change F (finiteEquation a (MvPolynomial.C Polynomial.X) (MvPolynomial.X 0) (MvPolynomial.X 1)
      (MvPolynomial.X 2) (MvPolynomial.X 3) (MvPolynomial.X 4)) =
        Polynomial.C (MvPolynomial.X 0 : R) * Polynomial.X^2 + Polynomial.C (constantTerm A false)
    rw [map_finiteEquation (R := S) (S := R[X]) F,ha]
    simp only [constantTerm,Bool.false_eq_true,ite_false,hC,h₀,h₁,h₂,h₃,h₄]
    rw [map_finiteEquation (R := R) (S := R[X]) Polynomial.C,map_zero]
    unfold finiteEquation
    ring
  · change F (infinityEquation a (MvPolynomial.C Polynomial.X) (MvPolynomial.X 0) (MvPolynomial.X 1)
      (MvPolynomial.X 2) (MvPolynomial.X 3) (MvPolynomial.X 4)) =
        Polynomial.C (MvPolynomial.X 0 : R) * Polynomial.X^2 + Polynomial.C (constantTerm A true)
    rw [map_infinityEquation (R := S) (S := R[X]) F,ha]
    simp only [constantTerm,ite_true,hC,h₀,h₁,h₂,h₃,h₄]
    rw [map_infinityEquation (R := R) (S := R[X]) Polynomial.C,map_zero]
    unfold infinityEquation
    ring

/-- The specialization of the constant term at the same marked
coordinate in either base chart. -/
def cubicIrreducibilityTest (A : CubicCoefficients ℂ) (b : Bool) : ℂ :=
  if b then infinityEquation A 1 0 1 0 0 0 else finiteEquation A 1 0 1 0 0 0

private theorem X_not_dvd_constantTerm (A : CubicCoefficients ℂ) (b : Bool)
    (hTest : cubicIrreducibilityTest A b ≠ 0) : ¬ (MvPolynomial.X 0 : R) ∣ constantTerm A b := by
  let v : Fin 4 → ℂ := ![0,1,0,0]
  let s : R →+* ℂ := MvPolynomial.eval₂Hom (Polynomial.evalRingHom 1) v
  have hs : s (MvPolynomial.X 0) = 0 := by simp [s,v]
  have hmap : (constantCoefficients A).map s = A := by
    simp [s,constantCoefficients,CubicCoefficients.map,LinearCoefficients.map]
  have ht : s (constantTerm A b) = cubicIrreducibilityTest A b := by
    cases b
    · simp only [constantTerm,cubicIrreducibilityTest,Bool.false_eq_true,ite_false,map_finiteEquation,hmap,map_zero]
      norm_num [s,v]
    · simp only [constantTerm,cubicIrreducibilityTest,ite_true,map_infinityEquation,hmap,map_zero]
      norm_num [s,v]
  rintro ⟨q,hq⟩
  have h := congrArg s hq
  rw [ht,map_mul,hs,zero_mul] at h
  exact hTest h

theorem chartHomogeneousCubic_irreducible_of_test (A : CubicCoefficients ℂ) (b : Bool)
    (hTest : cubicIrreducibilityTest A b ≠ 0) : Irreducible (cubicChartForm A b : S) := by
  apply (MulEquiv.irreducible_iff (f := splitLast.toRingEquiv.toMulEquiv)).mp
  change Irreducible (splitLast (cubicChartForm A b : S))
  rw [splitLast_cubicChartForm]
  exact irreducible_prime_mul_X_sq_add_constant (MvPolynomial.X_prime (i := 0)) (X_not_dvd_constantTerm A b hTest)

theorem chartHomogeneousQuotient_isDomain_of_test (A : CubicCoefficients ℂ) (b : Bool)
    (hTest : cubicIrreducibilityTest A b ≠ 0) :
    IsDomain (S ⧸ Ideal.span {(cubicChartForm A b : S)}) := by
  have h := chartHomogeneousCubic_irreducible_of_test A b hTest
  exact (Ideal.Quotient.isDomain_iff_prime _).mpr ((Ideal.span_singleton_prime h.ne_zero).mpr h.prime)

theorem witness_cubicIrreducibilityTest_ne_zero (b : Bool) :
    cubicIrreducibilityTest witnessCoefficients b ≠ 0 := by
  cases b <;> norm_num [cubicIrreducibilityTest,finiteEquation,finiteLinear,infinityEquation,infinityLinear,
    witnessCoefficients]

/-- The witness has an irreducible equation on each projective base chart. -/
theorem witnessChartHomogeneousCubic_irreducible (b : Bool) :
    Irreducible (cubicChartForm witnessCoefficients b : S) :=
  chartHomogeneousCubic_irreducible_of_test witnessCoefficients b (witness_cubicIrreducibilityTest_ne_zero b)

/-- The homogeneous coordinate ring of the witness is a domain on
both base charts. -/
theorem witnessChartHomogeneousQuotient_isDomain (b : Bool) :
    IsDomain (S ⧸ Ideal.span {(cubicChartForm witnessCoefficients b : S)}) := by
  have h := witnessChartHomogeneousCubic_irreducible b
  exact (Ideal.Quotient.isDomain_iff_prime _).mpr ((Ideal.span_singleton_prime h.ne_zero).mpr h.prime)

#print axioms witnessChartHomogeneousCubic_irreducible
#print axioms witnessChartHomogeneousQuotient_isDomain

end
end MumfordUpstream.CubicWitnessIrreducible
