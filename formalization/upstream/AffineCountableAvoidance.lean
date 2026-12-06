import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Prime.Topology
import OAI.AlgebraicGeometry.PlaneCurves.PolynomialAvoidance

/-! Countable closed conditions can be avoided by a closed point of
an integral affine variety over an uncountable algebraically closed field. -/

namespace Mumford.Betti

open MvPolynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- A field of finite type over a field is integral over the base. -/
theorem finiteType_field_isIntegral (k L : Type) [Field k] [Field L]
    [Algebra k L] [Algebra.FiniteType k L] : Algebra.IsIntegral k L := by
  obtain ⟨m, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k L)
  have hComp : f.toRingHom.comp MvPolynomial.C = algebraMap k L :=
    RingHom.ext (fun c => f.commutes c)
  rw [← algebraMap_isIntegral_iff, ← hComp]
  exact MvPolynomial.comp_C_integral_of_surjective_of_isJacobsonRing f.toRingHom hf

/-- Noether normalization reduces simultaneous nonvanishing on a
finitely generated domain to simultaneous polynomial nonvanishing. -/
theorem exists_algHom_avoiding_countable_nonzero
    {k A : Type} [Field k] [Uncountable k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    {ι : Type} [Countable ι] (a : ι → A) (ha : ∀ i, a i ≠ 0) :
    ∃ x : A →ₐ[k] k, ∀ i, x (a i) ≠ 0 := by
  classical
  obtain ⟨n, g, hg, hIntegral⟩ := exists_integral_inj_algHom_of_fg k A
  let B := MvPolynomial (Fin n) k
  let : Algebra B A := g.toRingHom.toAlgebra
  let : Algebra.IsIntegral B A := ⟨hIntegral⟩
  have hPolynomial (i : ι) :
      ∃ q : B, q ≠ 0 ∧ (algebraMap B A) q ∈ Ideal.span {a i} := by
    let I := Ideal.span {a i}
    have hI : I.under B ≠ ⊥ := Ideal.under_ne_bot_of_integral_mem
      (ha i) (Ideal.subset_span (Set.mem_singleton (a i)))
      (Algebra.IsIntegral.isIntegral (R := B) (a i))
    by_contra h
    apply hI
    apply eq_bot_iff.mpr
    intro q hq
    apply Ideal.mem_bot.mpr
    by_contra hn
    exact h ⟨q, hn, hq⟩
  choose q hq hMem using hPolynomial
  obtain ⟨point, hPoint⟩ := OAI.Nagata.Workers.W25.exists_countable_nonzero_eval_fin k n q hq
  let ev : B →ₐ[k] k := MvPolynomial.aeval point
  let P := RingHom.ker ev.toRingHom
  let : P.IsMaximal := RingHom.ker_isMaximal_of_surjective ev.toRingHom (fun t =>
    ⟨C t, by
      change ev (algebraMap k B t) = algebraMap k k t
      exact ev.commutes t⟩)
  have hKer : RingHom.ker (algebraMap B A) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot (algebraMap B A)).mp hg
  obtain ⟨Q, hQmax, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral P (hKer ▸ bot_le)
  have hAvoid (i : ι) : a i ∉ Q := by
    intro hi
    have hqIn : q i ∈ Q.under B := (Ideal.span_singleton_le_iff_mem Q).mpr hi (hMem i)
    rw [hQ] at hqIn
    exact hPoint i hqIn
  let : Q.IsMaximal := hQmax
  let L := A ⧸ Q
  let : Field L := Ideal.Quotient.field Q
  let π : A →ₐ[k] L := Ideal.Quotient.mkₐ k Q
  let : Algebra.FiniteType k L := Algebra.FiniteType.of_surjective π Ideal.Quotient.mk_surjective
  let : Algebra.IsAlgebraic k L :=
    Algebra.isAlgebraic_iff_isIntegral.mpr (finiteType_field_isIntegral k L)
  let x : L →ₐ[k] k := IsAlgClosed.lift
  refine ⟨x.comp π, fun i => ?_⟩
  change x (Ideal.Quotient.mk Q (a i)) ≠ 0
  exact (map_ne_zero_iff x x.injective).mpr
    (fun h => hAvoid i (Ideal.Quotient.eq_zero_iff_mem.mp h))

#print axioms exists_algHom_avoiding_countable_nonzero

/-- No countable family of proper closed subsets of the affine spectrum
covers its rational points. -/
theorem exists_algHom_outside_countable_closed_family
    {k A : Type} [Field k] [Uncountable k] [IsAlgClosed k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    {ι : Type} [Countable ι] (Z : ι → Set (PrimeSpectrum A))
    (hClosed : ∀ i, IsClosed (Z i)) (hProper : ∀ i, Z i ≠ Set.univ) :
    ∃ x : A →ₐ[k] k, ∀ i,
      (⟨RingHom.ker x.toRingHom, RingHom.ker_isPrime x.toRingHom⟩ : PrimeSpectrum A) ∉ Z i := by
  classical
  choose I hI using fun i => (PrimeSpectrum.isClosed_iff_zeroLocus_ideal (Z i)).mp (hClosed i)
  have hNonzero (i : ι) : ∃ a ∈ I i, a ≠ 0 := by
    by_contra h
    have hBot : I i = ⊥ := eq_bot_iff.mpr (fun a ha => Ideal.mem_bot.mpr (by
      by_contra hne
      exact h ⟨a, ha, hne⟩))
    apply hProper i
    rw [hI i, hBot, PrimeSpectrum.zeroLocus_bot]
  choose a ha hne using hNonzero
  obtain ⟨x, hx⟩ := exists_algHom_avoiding_countable_nonzero (k := k) a hne
  refine ⟨x, fun i h => hx i ?_⟩
  rw [hI i] at h
  exact h (ha i)

#print axioms exists_algHom_outside_countable_closed_family

end
end Mumford.Betti
