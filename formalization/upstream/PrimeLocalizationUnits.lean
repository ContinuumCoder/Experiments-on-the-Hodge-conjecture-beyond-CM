import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.GroupWithZero.Associated

/-! Units in a localization away from a prime differ from powers of
that prime by a unit of the original domain. -/

namespace MumfordUpstream

variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]

theorem unitLocalizationAwayPrime (f : R) [IsLocalization.Away f S] (hf : Prime f) (u : Sˣ) :
    ∃ m n : ℕ, ∃ v : Rˣ, (u : S) * algebraMap R S f ^ n = algebraMap R S (v.val * f ^ m) := by
  obtain ⟨n,x,hx⟩ := IsLocalization.Away.surj f (u : S)
  obtain ⟨k,y,hy⟩ := IsLocalization.Away.surj f (↑u⁻¹ : S)
  have hsub : Submonoid.powers f ≤ nonZeroDivisors R := by
    rintro _ ⟨i,rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero i hf.ne_zero)
  have hxy : x * y = f ^ (n + k) := by
    apply IsLocalization.injective S hsub
    rw [map_mul,← hx,← hy,map_pow,pow_add]
    rw [mul_mul_mul_comm,Units.mul_inv,one_mul]
  have hdiv : x ∣ f ^ (n + k) := ⟨y,hxy.symm⟩
  obtain ⟨m,_,hm⟩ := (dvd_prime_pow hf (n + k)).mp hdiv
  obtain ⟨v,hv⟩ := hm.symm
  exact ⟨m,n,v,hx.trans (congrArg (algebraMap R S) (hv.symm.trans (mul_comm _ _)))⟩

#print axioms unitLocalizationAwayPrime

end MumfordUpstream
