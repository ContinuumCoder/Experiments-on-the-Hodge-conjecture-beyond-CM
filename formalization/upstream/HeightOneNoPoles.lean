import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Localization.NumDen

/-! A rational coefficient which extends at the height-one points of a
factorial affine chart is a polynomial coefficient on that chart. -/

namespace MumfordUpstream.HeightOneNoPoles

variable {R K : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
  [UniqueFactorizationMonoid R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- The reduced denominator of a rational function is a unit if the function
has a denominator outside each height-one prime. -/
theorem isInteger_of_regular_at_heightOne (z : K)
    (h : ∀ (P : Ideal R) [P.IsPrime], P.height = 1 →
      ∃ (a b : R), b ∉ P ∧ z * algebraMap R K b = algebraMap R K a) :
    IsLocalization.IsInteger R z := by
  apply (IsFractionRing.isUnit_den_iff z).mp
  by_contra hu
  let d := IsFractionRing.den R z
  let n := IsFractionRing.num R z
  have hd0 : (d : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp d.2
  obtain ⟨p, hp, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hu hd0
  have hp' : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  let P : Ideal R := Ideal.span {p}
  let hP : P.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp'
  have hheight : P.height = 1 :=
    Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_iff_ne_zero.mpr hp.ne_zero) hp.not_isUnit
  obtain ⟨a, b, hb, hz⟩ := h P hheight
  have hn : z * algebraMap R K d = algebraMap R K n :=
    IsFractionRing.num_mul_den_eq_num_iff_eq.mpr rfl
  have hcross : n * b = a * d := by
    apply IsFractionRing.injective R K
    rw [map_mul, map_mul, ← hn, ← hz]
    ring
  have hpn : p ∣ n := by
    have hc : p ∣ n * b := hcross ▸ dvd_mul_of_dvd_right hpd a
    exact (hp'.dvd_mul.mp hc).resolve_right (fun hpb => hb (Ideal.mem_span_singleton.mpr hpb))
  exact hp.not_isUnit ((IsFractionRing.num_den_reduced R z) hpn hpd)

#print axioms isInteger_of_regular_at_heightOne

end MumfordUpstream.HeightOneNoPoles
