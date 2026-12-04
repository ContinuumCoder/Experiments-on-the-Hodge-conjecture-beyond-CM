import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Maximal

/-! A dominant polynomial family with integral target remains dominant
after restricting to a single integral parameter subscheme. -/

namespace Mumford.DoubleSolid

open scoped Polynomial nonZeroDivisors

noncomputable section

private theorem polynomial_mem_of_coeff_mem {S : Type*} [CommRing S]
    (Q : Ideal S[X]) (p : S[X]) (h : ∀ n, Polynomial.C (p.coeff n) ∈ Q) : p ∈ Q := by
  rw [Polynomial.as_sum_range_C_mul_X_pow p]
  exact Q.sum_mem (fun n _ => Q.mul_mem_right _ (h n))

/-- A single prime quotient of the parameter ring carries a dominant
family of polynomial maps to the integral target. -/
theorem exists_parameterPrime_preserving_injectivity {A S : Type*}
    [CommRing A] [IsDomain A] [CommRing S] (F : A →+* S[X])
    (hF : Function.Injective F) :
    ∃ P : Ideal S, P.IsPrime ∧
      Function.Injective ((Polynomial.mapRingHom (Ideal.Quotient.mk P)).comp F) := by
  let M := (nonZeroDivisors A).map F
  have hM : Disjoint (↑(⊥ : Ideal S[X]) : Set S[X]) M := by
    refine Set.disjoint_left.mpr ?_
    rintro _ hz ⟨a,ha,rfl⟩
    have he : F a = 0 := Ideal.mem_bot.mp hz
    exact mem_nonZeroDivisors_iff_ne_zero.mp ha (hF (he.trans (map_zero F).symm))
  obtain ⟨Q,hQ,_,hQM⟩ := (⊥ : Ideal S[X]).exists_le_prime_disjoint M hM
  let P := Q.comap Polynomial.C
  refine ⟨P,hQ.comap _,?_⟩
  let q := Ideal.Quotient.mk P
  let G := (Polynomial.mapRingHom q).comp F
  change Function.Injective G
  apply (injective_iff_map_eq_zero (f := G)).mpr
  intro a ha
  by_contra ha₀
  have hcoeff (n : ℕ) : Polynomial.C ((F a).coeff n) ∈ Q := by
    change (F a).coeff n ∈ P
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hz : (F a).map q = 0 := ha
    rw [← Polynomial.coeff_map, hz, Polynomial.coeff_zero]
  have haQ : F a ∈ Q := polynomial_mem_of_coeff_mem Q (F a) hcoeff
  exact Set.disjoint_left.mp hQM haQ ⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr ha₀, rfl⟩

#print axioms exists_parameterPrime_preserving_injectivity

end
end Mumford.DoubleSolid
