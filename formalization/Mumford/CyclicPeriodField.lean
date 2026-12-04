import Mumford.CubicIncidenceInterpolation
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-! The function fields of the Gaussian and Eisenstein period curves. -/

namespace Mumford.CyclicPeriodField

open Polynomial Mumford.Cubic

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

inductive CoverType
  | gaussian
  | eisenstein

def CoverType.coverDegree : CoverType → ℕ
  | .gaussian => 4
  | .eisenstein => 6

def CoverType.firstExponent : CoverType → ℕ
  | .gaussian => 1
  | .eisenstein => 2

theorem CoverType.coverDegree_ne_zero (b : CoverType) : b.coverDegree ≠ 0 := by cases b <;> decide

variable {K : Type*} [Field K]

/-- The product of the first four factors. -/
def firstBranchPolynomial (p : IncidenceIndex → K) : K[X] :=
  ∏ i : Fin 4, (X - C (p (.inl i)))

/-- The product of the last four factors. -/
def lastBranchPolynomial (p : IncidenceIndex → K) : K[X] :=
  ∏ i : Fin 4, (X - C (p (.inr i)))

def coverBranchPolynomial (b : CoverType) (p : IncidenceIndex → K) : K[X] :=
  (firstBranchPolynomial p) ^ b.firstExponent * lastBranchPolynomial p

private def lastBranchComplement (p : IncidenceIndex → K) : K[X] :=
  ∏ i ∈ Finset.univ.erase (0 : Fin 4), (X - C (p (.inr i)))

theorem coverBranchPolynomial_factor_simpleBranch (b : CoverType)
    (p : IncidenceIndex → K) (hp : Function.Injective p) :
    ∃ g : K[X], coverBranchPolynomial b p = (X - C (p (.inr 0))) * g ∧
      g.eval (p (.inr 0)) ≠ 0 := by
  refine ⟨firstBranchPolynomial p ^ b.firstExponent * lastBranchComplement p,?_,?_⟩
  · have h : lastBranchPolynomial p = (X - C (p (.inr 0))) * lastBranchComplement p := by
      exact (Finset.mul_prod_erase Finset.univ (fun i : Fin 4 => X - C (p (.inr i))) (Finset.mem_univ 0)).symm
    unfold coverBranchPolynomial
    rw [h]
    ac_rfl
  · change evalRingHom (p (.inr 0)) (firstBranchPolynomial p ^ b.firstExponent * lastBranchComplement p) ≠ 0
    rw [map_mul,map_pow]
    refine mul_ne_zero (pow_ne_zero _ ?_) ?_
    · unfold firstBranchPolynomial
      rw [map_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro j _
      change ((X - C (p (.inl j)) : K[X]).eval (p (.inr 0))) ≠ 0
      rw [eval_sub,eval_X,eval_C]
      exact sub_ne_zero.mpr (fun he => nomatch hp he)
    · unfold lastBranchComplement
      rw [map_prod]
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      change ((X - C (p (.inr j)) : K[X]).eval (p (.inr 0))) ≠ 0
      rw [eval_sub,eval_X,eval_C]
      exact sub_ne_zero.mpr (fun he => (Finset.ne_of_mem_erase hj) (Sum.inr_injective (hp he)).symm)

private theorem irreducible_over_ratFunc_of_simpleRoot (f g : K[X]) (a : K) (n : ℕ) (hn : n ≠ 0)
    (hf : f = (X - C a) * g) (hg : g.eval a ≠ 0) :
    Irreducible (X ^ n - C (algebraMap K[X] (RatFunc K) f)) := by
  let r : K[X] := X - C a
  let P : Ideal K[X] := Ideal.span {r}
  have hr : Prime r := (irreducible_X_sub_C a).prime
  have hP : P.IsPrime := (Ideal.span_singleton_prime hr.ne_zero).mpr hr
  let F : K[X][X] := X ^ n - C f
  have hMonic : F.Monic := monic_X_pow_sub_C f hn
  have hDeg : F.natDegree = n := by apply natDegree_X_pow_sub_C
  have hF : F.IsEisensteinAt P := by
    apply hMonic.isEisensteinAt_of_mem_of_notMem hP.ne_top
    · intro j hj
      rw [hDeg] at hj
      change (X ^ n - C f : K[X][X]).coeff j ∈ P
      rw [coeff_sub,coeff_X_pow,ite_eq_right (ne_of_lt hj),zero_sub]
      by_cases h : j = 0
      · subst j
        rw [coeff_C_zero]
        apply P.neg_mem
        rw [Ideal.mem_span_singleton,hf]
        exact dvd_mul_right _ _
      · rw [coeff_C_of_ne_zero h]
        simp
    · change (X ^ n - C f : K[X][X]).coeff 0 ∉ P ^ 2
      intro h
      have hF₀ : (X ^ n - C f : K[X][X]).coeff 0 = -f := by simp [coeff_X_pow,Ne.symm hn]
      rw [hF₀] at h
      have ht : f ∈ P ^ 2 := by simpa only [neg_neg] using (P ^ 2).neg_mem h
      change f ∈ Ideal.span {r} ^ 2 at ht
      rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,pow_two,hf] at ht
      have hd : r ∣ g :=
        (mul_dvd_mul_iff_left hr.ne_zero).mp ht
      exact hg ((dvd_iff_isRoot.mp hd).eq_zero)
  have hi := hF.irreducible hP hMonic.isPrimitive (by rw [hDeg]; omega)
  have h := (hMonic.irreducible_iff_irreducible_map_fraction_map (K := RatFunc K)).mp hi
  simpa [F, Polynomial.map_pow] using h

/-- The defining Kummer polynomial in the rational function field. -/
def coverPolynomial (b : CoverType) (p : IncidenceIndex → K) : (RatFunc K)[X] :=
  X ^ b.coverDegree - C (algebraMap K[X] (RatFunc K) (coverBranchPolynomial b p))

theorem coverPolynomial_irreducible (b : CoverType) (p : IncidenceIndex → K) (hp : Function.Injective p) :
    Irreducible (coverPolynomial b p) := by
  obtain ⟨g,hf,hg⟩ := coverBranchPolynomial_factor_simpleBranch b p hp
  exact irreducible_over_ratFunc_of_simpleRoot _ g _ b.coverDegree b.coverDegree_ne_zero hf hg

/-- The actual Gaussian or Eisenstein curve function field. -/
abbrev CurveField (b : CoverType) (p : IncidenceIndex → K) := AdjoinRoot (coverPolynomial b p)

abbrev coveringCoordinate (b : CoverType) (p : IncidenceIndex → K) : CurveField b p :=
  AdjoinRoot.root (coverPolynomial b p)

theorem coveringCoordinate_pow (b : CoverType) (p : IncidenceIndex → K) :
    coveringCoordinate b p ^ b.coverDegree =
      algebraMap (RatFunc K) (CurveField b p)
        (algebraMap K[X] (RatFunc K) (coverBranchPolynomial b p)) := by
  let g := AdjoinRoot.mk (coverPolynomial b p)
  have h : g (coverPolynomial b p) = 0 := AdjoinRoot.mk_self
  change g ((X : (RatFunc K)[X]) ^ b.coverDegree -
    C (algebraMap K[X] (RatFunc K) (coverBranchPolynomial b p))) = 0 at h
  rw [g.map_sub,g.map_pow] at h
  change g X ^ b.coverDegree = g (C (algebraMap K[X] (RatFunc K) (coverBranchPolynomial b p)))
  exact sub_eq_zero.mp h

/-- The rank over the base rational function field is the indicated degree. -/
theorem curveField_finrank (b : CoverType) (p : IncidenceIndex → K) :
    Module.finrank (RatFunc K) (CurveField b p) = b.coverDegree := by
  have hMonic : (coverPolynomial b p).Monic := monic_X_pow_sub_C _ b.coverDegree_ne_zero
  rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasisAux' hMonic), Fintype.card_fin]
  apply natDegree_X_pow_sub_C

#print axioms coverPolynomial_irreducible
#print axioms coveringCoordinate_pow
#print axioms curveField_finrank

end

end Mumford.CyclicPeriodField
