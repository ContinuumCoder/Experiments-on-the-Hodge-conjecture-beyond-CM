import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.FreeModule.Basic

/-! Quotients by monomial ideals, including all their powers, are free over the coefficient ring. -/

namespace MvPolynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {R σ : Type*} [CommRing R]

private abbrev Exponents := σ →₀ ℕ
private abbrev remainingExponents (s : Set (Exponents (σ := σ))) := {d : Exponents (σ := σ) // ¬ ∃ a ∈ s, a ≤ d}

private abbrev monomialIdeal (s : Set (Exponents (σ := σ))) : Ideal (MvPolynomial σ R) :=
  Ideal.span ((fun d => monomial d (1 : R)) '' s)

private def monomialComplementReadout (s : Set (Exponents (σ := σ))) :
    MvPolynomial σ R →ₗ[R] (remainingExponents s →₀ R) :=
  (Finsupp.lcomapDomain (R := R) (M := R) (Subtype.val : remainingExponents s → _) Subtype.val_injective).comp
    (basisMonomials σ R).repr.toLinearMap

private theorem monomialComplementReadout_apply (s : Set (Exponents (σ := σ)))
    (p : MvPolynomial σ R) (a : remainingExponents s) : monomialComplementReadout s p a = p.coeff a.val := rfl

private theorem monomialComplementReadout_surjective (s : Set (Exponents (σ := σ))) :
    Function.Surjective (monomialComplementReadout (R := R) s) := by
  intro p
  refine ⟨(basisMonomials σ R).repr.symm (p.mapDomain Subtype.val), ?_⟩
  simp only [monomialComplementReadout,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  exact Finsupp.leftInverse_lcomapDomain_mapDomain Subtype.val Subtype.val_injective p

private theorem monomialComplementReadout_ker (s : Set (Exponents (σ := σ))) :
    LinearMap.ker (monomialComplementReadout (R := R) s) = (monomialIdeal (R := R) s).restrictScalars R := by
  classical
  ext p
  change monomialComplementReadout s p = 0 ↔ p ∈ monomialIdeal (R := R) s
  rw [mem_ideal_span_monomial_image]
  constructor
  · intro h d hd
    by_contra hBad
    have hZero := DFunLike.congr_fun h (⟨d,hBad⟩ : remainingExponents s)
    rw [monomialComplementReadout_apply,Finsupp.zero_apply] at hZero
    exact (MvPolynomial.mem_support_iff.mp hd) hZero
  · intro h
    ext d
    rw [monomialComplementReadout_apply,Finsupp.zero_apply]
    by_contra hNonzero
    exact d.property (h d.val (MvPolynomial.mem_support_iff.mpr hNonzero))

/-- The residue classes of exactly the exponents outside a monomial ideal
give the coefficient-module isomorphism with a free finitely supported module. -/
def monomialQuotientLinearEquiv (s : Set (Exponents (σ := σ))) :
    (MvPolynomial σ R ⧸ monomialIdeal (R := R) s) ≃ₗ[R] (remainingExponents s →₀ R) := by
  have e := (monomialComplementReadout (R := R) s).quotKerEquivOfSurjective (monomialComplementReadout_surjective s)
  rw [monomialComplementReadout_ker] at e
  exact e

theorem monomialQuotient_free (s : Set (Exponents (σ := σ))) :
    Module.Free R (MvPolynomial σ R ⧸ monomialIdeal (R := R) s) :=
  Module.Free.of_equiv (monomialQuotientLinearEquiv (R := R) s).symm

private theorem monomialIdeal_mul (s t : Set (Exponents (σ := σ))) :
    monomialIdeal (R := R) s * monomialIdeal (R := R) t =
      monomialIdeal (R := R) (Set.image2 (· + ·) s t) := by
  unfold monomialIdeal
  rw [Ideal.span_mul_span]
  congr 1
  ext p
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    refine ⟨a + b,⟨a,ha,b,hb,rfl⟩,?_⟩
    change monomial (a+b) (1 : R) = monomial a 1 * monomial b 1
    rw [monomial_mul,one_mul]
  · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
    refine ⟨monomial a 1,⟨a,ha,rfl⟩,monomial b 1,⟨b,hb,rfl⟩,?_⟩
    change monomial a (1 : R) * monomial b 1 = monomial (a+b) 1
    rw [monomial_mul,one_mul]

/-- Every power is again monomial, so these quotient modules are free
without a characteristic or flatness restriction on the coefficients. -/
theorem monomialIdeal_pow_quotient_free (s : Set (Exponents (σ := σ))) (n : ℕ) :
    Module.Free R (MvPolynomial σ R ⧸ (monomialIdeal (R := R) s)^n) := by
  suffices h : ∃ t, (monomialIdeal (R := R) s)^n = monomialIdeal (R := R) t by
    obtain ⟨t,ht⟩ := h
    rw [ht]
    exact monomialQuotient_free t
  induction n with
  | zero =>
    refine ⟨{0},?_⟩
    simp [monomialIdeal,monomial_zero']
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨Set.image2 (·+·) t s,?_⟩
    rw [pow_succ,ht,monomialIdeal_mul]

#print axioms monomialQuotientLinearEquiv
#print axioms monomialIdeal_pow_quotient_free

end
end MvPolynomial
