import MumfordUpstream.CubicRelativeNewtonCenter
import MumfordUpstream.CubicRelativeBoundarySaturation
import OAI.AlgebraicGeometry.Resolution.Blowups.Affine.BlowupComplement

/-! In each relative toric chart, the complement of the center is the principal open of the exceptional coordinate product. -/

namespace MumfordUpstream.CubicAmbientTopology

open MvPolynomial AlgebraicGeometry CategoryTheory Mumford.Cubic Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.Resolution.Blowups.Affine.BlowupComplement.Construction

noncomputable section

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {A : Type} [CommRing A] [Nontrivial A]
private abbrev P := MvPolynomial (Fin 5) A

abbrev relativeToricBaseMap (a : Fin 29) : RelativeNewtonCoordinates A →ₐ[A] P (A := A) :=
  aeval fun k => ∏ i, X i ^ ray ((chart a).point i) k

private theorem coordinate_divisibility (a : Fin 29) :
    ∃ k : Fin 5, ∀ i : Fin 5,
      ray ((chart a).point i) k ≤ if i ∈ chartExceptionalAxes a then 3 else 0 := by
  revert a
  decide

private theorem exceptionalRay_nonzero (p : Fin 11) (k : Fin 5) (hp : 5 ≤ p.val) : ray p k ≠ 0 := by
  revert p k hp
  decide

private theorem toricMonomial (a : Fin 29) (k : Fin 5) :
    relativeToricBaseMap (A := A) a (X k) = monomial (Finsupp.equivFunOnFinite.symm (fun i => ray ((chart a).point i) k)) 1 := by
  rw [relativeToricBaseMap,aeval_X,prod_X_pow]
  apply congrArg (fun d : Fin 5 →₀ ℕ => monomial d (1 : A))
  ext i
  simp [Finsupp.indicator_apply]

omit [Nontrivial A] in
private theorem relativeExceptionalBoundary_monomial (a : Fin 29) :
    relativeExceptionalBoundaryEquation (A := A) a =
      monomial (Finsupp.indicator (chartExceptionalAxes a) (fun _ _ => 1)) 1 := by
  simpa only [relativeExceptionalBoundaryEquation,pow_one] using
    (MvPolynomial.prod_X_pow (R := A) (fun _ : Fin 5 => 1) (chartExceptionalAxes a))

private theorem exceptionalProduct_dvd_toricMonomial (a : Fin 29) (k : Fin 5) :
    relativeExceptionalBoundaryEquation (A := A) a ∣ relativeToricBaseMap a (X k) := by
  rw [relativeExceptionalBoundary_monomial,toricMonomial]
  apply monomial_dvd_monomial.mpr
  refine ⟨Or.inr ?_,dvd_rfl⟩
  intro i
  rw [Finsupp.indicator_apply]
  by_cases hi : i ∈ chartExceptionalAxes a
  · rw [dite_eq_left hi]
    have h := exceptionalRay_nonzero ((chart a).point i) k (Finset.mem_filter.mp hi).2
    change 1 ≤ ray ((chart a).point i) k
    omega
  · rw [dite_eq_right hi]
    exact Nat.zero_le _

private theorem toricMonomial_dvd_exceptionalPower (a : Fin 29) :
    ∃ k : Fin 5, relativeToricBaseMap (A := A) a (X k) ∣ (relativeExceptionalBoundaryEquation a)^3 := by
  obtain ⟨k,h⟩ := coordinate_divisibility a
  refine ⟨k,?_⟩
  rw [relativeExceptionalBoundary_monomial,toricMonomial,monomial_pow,one_pow]
  apply monomial_dvd_monomial.mpr
  refine ⟨Or.inr ?_,dvd_rfl⟩
  intro i
  change ray ((chart a).point i) k ≤ 3 * (Finsupp.indicator (chartExceptionalAxes a) (fun _ _ => 1)) i
  by_cases hi : i ∈ chartExceptionalAxes a
  · rw [Finsupp.indicator_apply,dite_eq_left hi,mul_one]
    have := h i
    rw [ite_eq_left hi] at this
    omega
  · rw [Finsupp.indicator_apply,dite_eq_right hi,mul_zero]
    have := h i
    rw [ite_eq_right hi] at this
    omega

/-- The result only concerns the open complement. In particular, the
ambient parameter algebra need not be a domain. -/
theorem relativeToricPreimage_centerComplement (a : Fin 29) :
    (Spec.map (CommRingCat.ofHom (relativeToricBaseMap (A := A) a).toRingHom)) ⁻¹ᵁ
        affineCenterComplement (relativeAmpleMonomialIdeal A) =
      PrimeSpectrum.basicOpen (relativeExceptionalBoundaryEquation (A := A) a) := by
  let f := (relativeToricBaseMap (A := A) a).toRingHom
  let O := relativeNewtonOriginIdeal A
  let J := relativeAmpleMonomialIdeal A
  let t := relativeExceptionalBoundaryEquation (A := A) a
  ext x
  change (¬ J ≤ x.asIdeal.comap f) ↔ t ∉ x.asIdeal
  have hO : O ≤ x.asIdeal.comap f ↔ t ∈ x.asIdeal := by
    change Ideal.span (Set.range X) ≤ x.asIdeal.comap f ↔ _
    rw [Ideal.span_le]
    change (∀ g, g ∈ Set.range X → f g ∈ x.asIdeal) ↔ _
    constructor
    · intro h
      obtain ⟨k,hk⟩ := toricMonomial_dvd_exceptionalPower (A := A) a
      have hm : f (X k) ∈ x.asIdeal := h _ (Set.mem_range_self k)
      exact x.isPrime.mem_of_pow_mem 3 (Ideal.mem_of_dvd x.asIdeal hk hm)
    · rintro h _ ⟨k,rfl⟩
      exact Ideal.mem_of_dvd x.asIdeal (exceptionalProduct_dvd_toricMonomial a k) h
  apply not_congr
  rw [← hO]
  constructor
  · intro h
    have hJ : O^90 ≤ J := by
      change relativeNewtonOriginIdeal A ^ 90 ≤ relativeAmpleMonomialIdeal A
      exact relativeOriginIdeal_pow_le_ampleMonomialIdeal A
    have hP : O^90 ≤ x.asIdeal.comap f := hJ.trans h
    have hPr : (x.asIdeal.comap f).IsPrime := x.isPrime.comap f
    have hr := Ideal.radical_mono hP
    rw [Ideal.radical_pow _ (by decide : 90 ≠ 0),hPr.radical] at hr
    exact Ideal.le_radical.trans hr
  · exact fun h => (relativeAmpleMonomialIdeal_le_origin A).trans h

#print axioms relativeToricPreimage_centerComplement

end
end MumfordUpstream.CubicAmbientTopology
