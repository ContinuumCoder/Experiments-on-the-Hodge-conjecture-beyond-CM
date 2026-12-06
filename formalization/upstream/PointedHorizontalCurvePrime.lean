import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! A prescribed nonzero parameter in a Noetherian local domain
remains nonzero on a one-dimensional integral quotient. -/

namespace MumfordUpstream.PointedHorizontalCurvePrime

open IsLocalRing
open scoped Classical

noncomputable section

private theorem height_eq_one_of_parameter_in_nonzero_primes
    {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A]
    (r : A) (hr : r ≠ 0) (hrm : r ∈ maximalIdeal A)
    (hall : ∀ (P : Ideal A), P.IsPrime → P ≠ ⊥ → r ∈ P) :
    (maximalIdeal A).height = 1 := by
  let M := maximalIdeal A
  let K := Ideal.span {r}
  have hK : K ≤ M := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hrm)
  have hon : 1 ≤ K.height :=
    Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hr)
  have hMin (P : Ideal A) (hp : P ∈ K.minimalPrimes) : P.height = 1 :=
    le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes K P hp)
      (hon.trans (Ideal.height_mono hp.le))
  refine le_antisymm ?_ (hon.trans (Ideal.height_mono hK))
  by_contra hn
  have hm : M ∉ K.minimalPrimes := fun hm => hn (hMin M hm).le
  have hnot : ¬(M : Set A) ⊆ ⋃ P ∈ K.minimalPrimes, (P : Set A) :=
    (Ideal.subset_iUnion_iff_mem_of_isMaximal_of_finite
      K.finite_minimalPrimes_of_isNoetherianRing ⊥ ⊥ (fun P hp _ _ => hp.isPrime)
      bot_ne_top bot_ne_top).not.mpr hm
  obtain ⟨s, hs, havoid⟩ := Set.not_subset.mp hnot
  have hs0 : s ≠ 0 := by
    intro he
    obtain ⟨P, hp, _⟩ := Ideal.exists_minimalPrimes_le hK
    exact havoid (Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr ⟨hp, he ▸ P.zero_mem⟩⟩)
  let L := Ideal.span {s}
  obtain ⟨P, hp, _⟩ := Ideal.exists_minimalPrimes_le (J := M)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hs) : L ≤ M)
  let : P.IsPrime := hp.isPrime
  have hPle : P.height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes L P hp
  have hsp : s ∈ P := hp.le (Ideal.subset_span (Set.mem_singleton s))
  have hPr : r ∈ P := hall P hp.isPrime (fun he => hs0 (by simpa only [he, Ideal.mem_bot] using hsp))
  obtain ⟨Q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le (J := P)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hPr) : K ≤ P)
  let : Q.IsPrime := hq.isPrime
  have hQ : Q.height = 1 := hMin Q hq
  let : Q.FiniteHeight := Q.finiteHeight_iff.mpr (Or.inr (by simp [hQ]))
  have hQP : Q = P := by
    by_contra hne
    have hlt := Ideal.height_strict_mono_of_isPrime (lt_of_le_of_ne hqp hne)
    exact (not_lt_of_ge hPle) (hQ ▸ hlt)
  exact havoid (Set.mem_iUnion.mpr ⟨Q, Set.mem_iUnion.mpr ⟨hq, hQP.symm ▸ hsp⟩⟩)

/-- A maximal prime avoiding the parameter defines a one-dimensional
domain quotient in which the same parameter survives. -/
theorem exists_prime_quotient_dimension_one (R : Type) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsLocalRing R] (r : R) (hr : r ≠ 0) (hrm : r ∈ maximalIdeal R) :
    ∃ p : PrimeSpectrum R, r ∉ p.asIdeal ∧ ringKrullDim (R ⧸ p.asIdeal) = 1 := by
  let S := Localization.Away r
  let : Nontrivial S :=
    (IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors hr)).nontrivial
  obtain ⟨M, hM⟩ := Ideal.exists_maximal S
  let f := algebraMap R S
  let I := M.comap f
  let : I.IsPrime := hM.isPrime.comap f
  have hIr : r ∉ I := by
    intro hr'
    have hdis := (IsLocalization.disjoint_under_iff (Submonoid.powers r) S M).mpr hM.ne_top
    exact Set.disjoint_left.mp hdis (Submonoid.mem_powers r) hr'
  have hmax (P : Ideal R) (hp : P.IsPrime) (hIP : I ≤ P) (hPr : r ∉ P) : P = I := by
    have hdis : Disjoint (Submonoid.powers r : Set R) (P : Set R) := by
      apply Set.disjoint_left.mpr
      rintro _ ⟨n, rfl⟩ h
      exact hPr (hp.mem_of_pow_mem n h)
    have hpe : M = P.map f := by
      apply hM.eq_of_le (IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers r) S P hp hdis).ne_top
      rw [← IsLocalization.map_under (Submonoid.powers r) S M]
      exact Ideal.map_mono hIP
    exact (IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers r) S hp hdis).symm.trans
      (congrArg (Ideal.comap f) hpe.symm)
  let A := R ⧸ I
  let g : R →+* A := Ideal.Quotient.mk I
  let : IsLocalHom g := IsLocalHom.of_surjective g Ideal.Quotient.mk_surjective
  let : IsLocalRing A := IsLocalRing.of_surjective g Ideal.Quotient.mk_surjective
  have hs := Ideal.Quotient.eq_zero_iff_mem.not.mpr hIr
  have hsm : g r ∈ maximalIdeal A := by
    change ¬ IsUnit (g r)
    rw [isUnit_map_iff]
    exact hrm
  have hall (P : Ideal A) (hp : P.IsPrime) (hp0 : P ≠ ⊥) : g r ∈ P := by
    by_contra hn
    have hk : RingHom.ker g = I := Ideal.mk_ker
    have hIP : I ≤ P.comap g := hk.symm.le.trans (Ideal.ker_le_comap g)
    have he := hmax (P.comap g) (hp.comap g) hIP hn
    apply hp0
    apply Ideal.comap_injective_of_surjective g Ideal.Quotient.mk_surjective
    exact he.trans hk.symm
  have hdim : ringKrullDim A = 1 := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    exact congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞))
      (height_eq_one_of_parameter_in_nonzero_primes (g r) hs hsm hall)
  exact ⟨⟨I, inferInstance⟩, hIr, hdim⟩

#print axioms exists_prime_quotient_dimension_one

end
end MumfordUpstream.PointedHorizontalCurvePrime
