import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.LocalRing.Quotient

/-! A horizontal curve through a closed point of a family over a
curve, at the level of the local ring. The prime is chosen by avoiding
the uniformizer, rather than by choosing an unspecified point in the
generic fiber. -/

namespace Mumford.LocalHorizontalCurve

open Ideal

noncomputable section

set_option maxHeartbeats 1300000

private theorem localDimension_le_one_of_all_nonzero_primes {R : Type*} [CommRing R]
    [IsDomain R] [IsNoetherianRing R] [IsLocalRing R] (t : R) (ht : t ≠ 0)
    (hm : t ∈ IsLocalRing.maximalIdeal R)
    (hall : ∀ p : Ideal R, p.IsPrime → p ≠ ⊥ → t ∈ p) :
    (IsLocalRing.maximalIdeal R).height ≤ 1 := by
  classical
  let M := IsLocalRing.maximalIdeal R
  let I := Ideal.span ({t} : Set R)
  have hI : I ≤ M := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm)
  have hP (p : Ideal R) (hp : p ∈ I.minimalPrimes) : p.height ≤ 1 := by
    exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes I p hp
  have h0 (p : Ideal R) (hp : p ∈ I.minimalPrimes) : p ≠ ⊥ := by
    intro h
    exact ht (Ideal.mem_bot.mp (h ▸ hp.le (Ideal.subset_span (Set.mem_singleton t))))
  by_contra hn
  have hcover : ¬ (M : Set R) ⊆ ⋃ p ∈ I.minimalPrimes, (p : Set R) := by
    intro hc
    have hM := (Ideal.subset_iUnion_iff_mem_of_isMaximal_of_finite (M := M)
      I.finite_minimalPrimes_of_isNoetherianRing (⊥ : Ideal R) ⊥
      (fun p hp _ _ => hp.isPrime) bot_ne_top bot_ne_top).mp hc
    exact hn (hP M hM)
  obtain ⟨g,hgM,hg⟩ := Set.not_subset.mp hcover
  let J := Ideal.span ({g} : Set R)
  have hJ : J ≤ M := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hgM)
  obtain ⟨q,hq,_⟩ := Ideal.exists_minimalPrimes_le hJ
  have hgq : g ∈ q := hq.le (Ideal.subset_span (Set.mem_singleton g))
  have hg₀ : g ≠ 0 := by
    obtain ⟨p,hp,_⟩ := Ideal.exists_minimalPrimes_le hI
    intro hz
    exact hg (Set.mem_iUnion₂.mpr ⟨p,hp,hz.symm ▸ p.zero_mem⟩)
  have hq₀ : q ≠ ⊥ := fun h => hg₀ (Ideal.mem_bot.mp (h ▸ hgq))
  let : q.IsPrime := hq.isPrime
  have htq : I ≤ q := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hall q hq.isPrime hq₀))
  obtain ⟨p,hp,hpq⟩ := Ideal.exists_minimalPrimes_le htq
  let : p.IsPrime := hp.isPrime
  have hqh : q.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes J q hq
  have hph : 1 ≤ p.height := by
    have h := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr (h0 p hp))
    simpa only [Ideal.height_bot, zero_add] using h
  have he : p = q := by
    by_contra h
    have hle := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hpq h)
    have : (2 : ℕ∞) ≤ 1 := (show (2 : ℕ∞) ≤ p.height + 1 from add_le_add_left hph 1).trans
      (hle.trans hqh)
    norm_num at this
  exact hg (Set.mem_iUnion₂.mpr ⟨p,hp,he.symm ▸ hgq⟩)

/-- A nonzero uniformizer in a local domain lies outside a prime whose
quotient has dimension at most one. Its image stays a nonzero element
of the maximal ideal, so the quotient has dimension one. -/
theorem exists_localCurve_prime_avoiding {R : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsLocalRing R] (t : R) (ht : t ≠ 0)
    (hm : t ∈ IsLocalRing.maximalIdeal R) :
    ∃ p : Ideal R, p.IsPrime ∧ t ∉ p ∧
      ((IsLocalRing.maximalIdeal R).map (Ideal.Quotient.mk p)).height = 1 := by
  classical
  let C : Set (Ideal R) := {p | p.IsPrime ∧ t ∉ p}
  have hC : C.Nonempty := ⟨⊥, inferInstance, fun h => ht (Ideal.mem_bot.mp h)⟩
  obtain ⟨p : Ideal R,hp,hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R R) C hC
  let : p.IsPrime := hp.1
  let S := R ⧸ p
  let π := Ideal.Quotient.mk p
  let : IsLocalRing S := IsLocalRing.of_surjective' π Ideal.Quotient.mk_surjective
  let u := π t
  let M := IsLocalRing.maximalIdeal R
  have hM : M.map π = IsLocalRing.maximalIdeal S := by
    exact IsLocalRing.map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective
  have hu : u ≠ 0 := fun h => hp.2 (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have huM : u ∈ IsLocalRing.maximalIdeal S := hM ▸ Ideal.mem_map_of_mem π hm
  have ha (q : Ideal S) (hq : q.IsPrime) (hq₀ : q ≠ ⊥) : u ∈ q := by
    by_contra h
    let Q : Ideal R := q.comap π
    have hQ : Q ∈ C := ⟨hq.comap π, h⟩
    have hpQ : p ≤ Q := by
      intro x hx
      change π x ∈ q
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact q.zero_mem
    have he : p = Q := by
      by_contra hn
      exact hmax Q hQ (lt_of_le_of_ne hpQ hn)
    have hs : Q.map π = q := Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective q
    rw [← he] at hs
    exact hq₀ (hs.symm.trans (Ideal.map_quotient_self p))
  refine ⟨p,hp.1,hp.2,?_⟩
  rw [hM]
  refine le_antisymm (localDimension_le_one_of_all_nonzero_primes u hu huM ha) ?_
  have hn : IsLocalRing.maximalIdeal S ≠ ⊥ := fun h => hu (Ideal.mem_bot.mp (h ▸ huM))
  have h := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hn)
  simpa only [Ideal.height_bot, zero_add] using h

#print axioms exists_localCurve_prime_avoiding

end
end Mumford.LocalHorizontalCurve
