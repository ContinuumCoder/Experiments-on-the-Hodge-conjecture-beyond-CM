import Mumford.LocalHorizontalCurve
import Mumford.QuotientLocalization
import OAI.AlgebraicGeometry.Cycle.ComponentClosedPointDimension
import Mathlib.Algebra.Polynomial.FieldDivision

/-! Through a prescribed closed point of an affine family, the local
horizontal prime cuts out an integral curve in the original affine scheme. -/

namespace Mumford.LocalHorizontalCurve

open Ideal
open OAI.AlgebraicGeometry.Cycle.ComponentClosedPointDimension
open scoped Polynomial

noncomputable section

set_option maxHeartbeats 1600000

theorem exists_affineCurve_prime_avoiding {k R : Type} [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R] (M : Ideal R) [M.IsMaximal]
    (t : R) (ht : t ≠ 0) (htM : t ∈ M) :
    ∃ q : Ideal R, q.IsPrime ∧ q ≤ M ∧ t ∉ q ∧ ringKrullDim (R ⧸ q) = 1 := by
  let S := Localization.AtPrime M
  let μ := algebraMap R S
  let N := IsLocalRing.maximalIdeal S
  have hNM : N.comap μ = M := IsLocalization.AtPrime.under_maximalIdeal S M
  have htN : μ t ∈ N := by
    change t ∈ N.comap μ
    rw [hNM]
    exact htM
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  obtain ⟨P,hP,hPt,hPdim⟩ := exists_localCurve_prime_avoiding (μ t)
    (fun hz => ht (IsLocalization.injective S M.primeCompl_le_nonZeroDivisors (hz.trans (map_zero μ).symm)))
    htN
  let q := P.comap μ
  let : P.IsPrime := hP
  let : q.IsPrime := hP.comap μ
  have hqM : q ≤ M := hNM ▸ Ideal.comap_mono (IsLocalRing.le_maximalIdeal hP.ne_top)
  refine ⟨q,inferInstance,hqM,hPt,?_⟩
  have hqP : q.map μ = P := IsLocalization.map_under M.primeCompl S P
  let A := R ⧸ q
  let B := S ⧸ q.map μ
  let π := Ideal.Quotient.mk q
  let m := M.map π
  let : m.IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le (f := π) Ideal.Quotient.mk_surjective
    (by
      change RingHom.ker (Ideal.Quotient.mk q) ≤ M
      rw [Ideal.mk_ker]
      exact hqM)
  have hm : m.comap π = M := by
    rw [Ideal.comap_map_quotientMk, sup_eq_right.mpr hqM]
  have hmS : M.primeCompl.map π = m.primeCompl := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change π y ∉ m
      exact fun h => hy (hm ▸ h)
    · intro hx
      obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨y,fun hy => hx (Ideal.mem_map_of_mem π hy),rfl⟩
  let : Algebra A B := (Mumford.QuotientLocalization.quotientMap (S := S) q).toAlgebra
  let : IsLocalization.AtPrime B m := by
    change IsLocalization m.primeCompl B
    rw [← hmS]
    exact Mumford.QuotientLocalization.quotientMap_isLocalization M.primeCompl q
  let : IsLocalRing B := IsLocalization.AtPrime.isLocalRing B m
  have hMax : N.map (Ideal.Quotient.mk (q.map μ)) = IsLocalRing.maximalIdeal B :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hdim : ringKrullDim B = 1 := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hMax]
    have h : (N.map (Ideal.Quotient.mk (q.map μ))).height = 1 := by
      generalize q.map μ = P' at hqP ⊢
      subst P'
      exact hPdim
    exact congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞)) h
  rw [← Algebra.FiniteType.height_eq_ringKrullDim_of_isMaximal (k := k) m,
    ← IsLocalization.AtPrime.ringKrullDim_eq_height m B]
  exact hdim

#print axioms exists_affineCurve_prime_avoiding

/-- For an affine integral family dominant over the complex parameter
line, the horizontal curve can be chosen through a specified complex
point. The restriction of the parameter to the curve stays dominant. -/
theorem exists_affineCurve_through_parameterPoint {R : Type} [CommRing R] [IsDomain R]
    [Algebra ℂ R] [Algebra.FiniteType ℂ R] (φ : ℂ[X] →ₐ[ℂ] R) (hφ : Function.Injective φ)
    (χ : R →ₐ[ℂ] ℂ) (z : ℂ)
    (hz : χ (φ Polynomial.X) = z) :
    ∃ q : Ideal R, q.IsPrime ∧ q ≤ RingHom.ker χ.toRingHom ∧ ringKrullDim (R ⧸ q) = 1 ∧
      Function.Injective ((Ideal.Quotient.mk q).comp φ.toRingHom) := by
  let M := RingHom.ker χ.toRingHom
  have hs : Function.Surjective χ := fun c => ⟨algebraMap ℂ R c, χ.commutes c⟩
  let : M.IsMaximal := RingHom.ker_isMaximal_of_surjective χ.toRingHom hs
  let p : ℂ[X] := Polynomial.X - Polynomial.C z
  let t := φ p
  have hp : p ≠ 0 := by
    intro h
    have h₁ := congrArg (fun a : ℂ[X] => a.coeff 1) h
    simp [p] at h₁
  have ht : t ≠ 0 := fun h => hp (hφ (h.trans (map_zero φ).symm))
  have htM : t ∈ M := by
    change χ (φ (Polynomial.X - Polynomial.C z)) = 0
    rw [map_sub, map_sub, hz, show φ (Polynomial.C z) = algebraMap ℂ R z from φ.commutes z,
      χ.commutes]
    change z - z = 0
    exact sub_self z
  obtain ⟨q,hq,hqM,hqt,hdim⟩ := exists_affineCurve_prime_avoiding (k := ℂ) M t ht htM
  refine ⟨q,hq,hqM,hdim,?_⟩
  let Q := q.comap φ.toRingHom
  let N := M.comap φ.toRingHom
  let : Q.IsPrime := hq.comap _
  have hQN : Q ≤ N := Ideal.comap_mono hqM
  have htN : p ∈ N := htM
  have hQ : Q = ⊥ := by
    by_contra hn
    have hmax : Q.IsMaximal := Ideal.isMaximal_of_isPrime_of_ne_bot Q hn
    have hne : N ≠ ⊤ := by
      intro he
      exact (Ideal.IsMaximal.ne_top (inferInstance : M.IsMaximal)) (Ideal.comap_eq_top_iff.mp he)
    obtain he := hmax.eq_of_le hne hQN
    have hpQ : p ∈ Q := he.symm ▸ htN
    exact hqt hpQ
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  refine (?_ : RingHom.ker ((Ideal.Quotient.mk q).comp φ.toRingHom) = Q).trans hQ
  ext a
  change Ideal.Quotient.mk q (φ a) = 0 ↔ φ a ∈ q
  exact Ideal.Quotient.eq_zero_iff_mem

#print axioms exists_affineCurve_through_parameterPoint

end
end Mumford.LocalHorizontalCurve
