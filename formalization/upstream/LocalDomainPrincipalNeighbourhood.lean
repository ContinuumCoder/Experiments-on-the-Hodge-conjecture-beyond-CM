import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.Away.Basic

/-! A domain stalk on a reduced Noetherian affine scheme has an integral principal neighborhood. -/

namespace MumfordUpstream

open Set
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 100000

variable {R : Type} [CommRing R] [IsNoetherianRing R] [IsReduced R]

private theorem minimalPrimes_eq_of_le_domainStalk (p : Ideal R) [p.IsPrime]
    [IsDomain (Localization.AtPrime p)] {q₁ q₂ : Ideal R}
    (h₁ : q₁ ∈ minimalPrimes R) (h₂ : q₂ ∈ minimalPrimes R) (hq₁ : q₁ ≤ p) (hq₂ : q₂ ≤ p) :
    q₁ = q₂ := by
  let A := Localization.AtPrime p
  have hmap {q : Ideal R} (hq : q ∈ minimalPrimes R) (hle : q ≤ p) :
      (q.map (algebraMap R A)).under R = (⊥ : Ideal A).under R := by
    let : q.IsPrime := hq.isPrime
    have hu : (q.map (algebraMap R A)).under R = q :=
      Ideal.under_map_of_isLocalizationAtPrime p hle
    have hm : q.map (algebraMap R A) ∈ minimalPrimes A := by
      change q.map (algebraMap R A) ∈ (⊥ : Ideal A).minimalPrimes
      rw [← (Ideal.map_bot : (⊥ : Ideal R).map (algebraMap R A) = ⊥),
        IsLocalization.minimalPrimes_map p.primeCompl A]
      change (q.map (algebraMap R A)).under R ∈ minimalPrimes R
      rwa [hu]
    rw [IsDomain.minimalPrimes_eq_singleton_bot] at hm
    exact congrArg (Ideal.under R) hm
  let : q₁.IsPrime := h₁.isPrime
  let : q₂.IsPrime := h₂.isPrime
  rw [← Ideal.under_map_of_isLocalizationAtPrime (S := A) p hq₁,
    ← Ideal.under_map_of_isLocalizationAtPrime (S := A) p hq₂]
  exact (hmap h₁ hq₁).trans (hmap h₂ hq₂).symm

private theorem away_isDomain_of_only_minimalPrime (r : R) (q : Ideal R)
    (hq : q ∈ minimalPrimes R) (hr : r ∉ q)
    (h : ∀ J ∈ minimalPrimes R, r ∉ J → J = q) : IsDomain (Localization.Away r) := by
  let B := Localization.Away r
  let j := algebraMap R B
  let : q.IsPrime := hq.isPrime
  have hd : Disjoint (Submonoid.powers r : Set R) (q : Set R) :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime r).mpr hr
  let Q := q.map j
  have hQ : Q.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers r) B q inferInstance hd
  have hq' : Q.under R = q := IsLocalization.under_map_of_isPrime_disjoint (.powers r) B inferInstance hd
  have hSingle : minimalPrimes B = {Q} := by
    ext J
    rw [Set.mem_singleton_iff]
    have hMP : J ∈ minimalPrimes B ↔ J.under R ∈ minimalPrimes R := by
      change J ∈ (⊥ : Ideal B).minimalPrimes ↔ _
      rw [← (Ideal.map_bot : (⊥ : Ideal R).map (algebraMap R B) = ⊥),
        IsLocalization.minimalPrimes_map (Submonoid.powers r) B]
      rfl
    constructor
    · intro hJ
      have hPr : J.IsPrime := hJ.isPrime
      have hMin := hMP.mp hJ
      have hD := (IsLocalization.isPrime_iff_isPrime_disjoint (Submonoid.powers r) B J).mp hPr
      let : (J.under R).IsPrime := hMin.isPrime
      have hu : r ∉ J.under R := (Ideal.disjoint_powers_iff_notMem_of_isPrime r).mp hD.2
      have hJ' : J.under R = q := h _ hMin hu
      exact (IsLocalization.map_under (Submonoid.powers r) B J).symm.trans
        (congrArg (Ideal.map j) hJ')
    · rintro rfl
      exact hMP.mpr (hq'.symm ▸ hq)
  have hbot : Q = ⊥ := by
    have he := (Ideal.sInf_minimalPrimes (I := (⊥ : Ideal B)))
    change sInf (minimalPrimes B) = _ at he
    rwa [hSingle,sInf_singleton,Ideal.radical_bot_of_isReduced] at he
  have hB : (⊥ : Ideal B).IsPrime := hbot ▸ hQ
  let : IsDomain (B ⧸ (⊥ : Ideal B)) := (Ideal.Quotient.isDomain_iff_prime (⊥ : Ideal B)).mpr hB
  exact (RingEquiv.quotientBot B).symm.toMulEquiv.isDomain _

/-- Finitely many other minimal primes can be removed simultaneously
by an element outside the chosen prime. The localization is then a domain. -/
theorem exists_domain_principalNeighbourhood (p : Ideal R) [p.IsPrime]
    [IsDomain (Localization.AtPrime p)] : ∃ r : R, r ∉ p ∧ IsDomain (Localization.Away r) := by
  classical
  obtain ⟨q,hq,hqp⟩ := Ideal.exists_minimalPrimes_le (show (⊥ : Ideal R) ≤ p from bot_le)
  let S := (Ideal.finite_minimalPrimes_of_isNoetherianRing R ⊥).toFinset.erase q
  have hS (j : Ideal R) : j ∈ S ↔ j ∈ minimalPrimes R ∧ j ≠ q := by
    simp [S,and_comm]
  have hChoice (j : Ideal R) (hj : j ∈ S) : ∃ a : R, a ∈ j ∧ a ∉ p := by
    obtain ⟨hm,hne⟩ := (hS j).mp hj
    by_contra! h
    exact hne (minimalPrimes_eq_of_le_domainStalk p hm hq (fun a ha => h a ha) hqp)
  choose a ha₁ ha₂ using hChoice
  let b (j : Ideal R) := if h : j ∈ S then a j h else 1
  let r := ∏ j ∈ S, b j
  have hr : r ∉ p := by
    change (∏ j ∈ S, b j) ∉ p
    rw [Ideal.IsPrime.prod_mem_iff]
    rintro ⟨j,hj,hb⟩
    exact ha₂ j hj (by simpa only [b,dite_eq_left hj] using hb)
  have hr' (j : Ideal R) (hj : j ∈ S) : r ∈ j := by
    let : j.IsPrime := ((hS j).mp hj).1.isPrime
    change (∏ k ∈ S, b k) ∈ j
    rw [Ideal.IsPrime.prod_mem_iff]
    exact ⟨j,hj,by simpa only [b,dite_eq_left hj] using ha₁ j hj⟩
  refine ⟨r,hr,away_isDomain_of_only_minimalPrime r q hq (fun h => hr (hqp h)) ?_⟩
  intro J hJ h
  by_contra hne
  exact h (hr' J ((hS J).mpr ⟨hJ,hne⟩))

#print axioms exists_domain_principalNeighbourhood

end
end MumfordUpstream
