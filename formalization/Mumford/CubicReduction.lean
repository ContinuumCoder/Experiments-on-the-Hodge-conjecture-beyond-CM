import Mathlib

/-! # Good reduction of the critical-value tests

The coefficient ring can be a localization of the integers at the prime of
reduction. Degree preservation is recorded for the polynomials being tested.
-/

namespace Mumford.Cubic

open Polynomial

section GoodReduction

variable {R F K : Type*} [CommRing R] [Field F] [Field K]
    (reduction : R →+* F) (embedding : R →+* K) (hinj : Function.Injective embedding)
    (f g : R[X])
    (hf : (f.map reduction).natDegree = f.natDegree)
    (hg : (g.map reduction).natDegree = g.natDegree)

include hinj hf hg

/-- A nonzero resultant after degree-preserving reduction implies a nonzero
resultant after embedding the coefficient ring into a field. -/
theorem resultant_ne_zero_of_good_reduction
    (hres : (f.map reduction).resultant (g.map reduction) ≠ 0) :
    (f.map embedding).resultant (g.map embedding) ≠ 0 := by
  have hred : reduction (f.resultant g) ≠ 0 := by
    simpa only [hf, hg, resultant_map_map] using hres
  have hsource : f.resultant g ≠ 0 := fun h => hred (by rw [h, map_zero])
  simpa only [natDegree_map_eq_of_injective hinj, resultant_map_map] using
    show embedding (f.resultant g) ≠ 0 from fun h => hsource (hinj (h.trans (map_zero embedding).symm))

/-- Coprimality after degree-preserving reduction lifts to the fraction field
or any other field into which the coefficient ring embeds. -/
theorem isCoprime_of_good_reduction
    (hcoprime : IsCoprime (f.map reduction) (g.map reduction)) :
    IsCoprime (f.map embedding) (g.map embedding) := by
  have hres := resultant_ne_zero_of_good_reduction reduction embedding hinj f g hf hg
    (resultant_ne_zero _ _ hcoprime)
  have hnotboth : f.map embedding ≠ 0 ∨ g.map embedding ≠ 0 := by
    by_contra! h
    rw [(Polynomial.map_eq_zero_iff hinj).mp h.1, (Polynomial.map_eq_zero_iff hinj).mp h.2] at hcoprime
    obtain ⟨a, b, hab⟩ := hcoprime
    simp at hab
  by_contra h
  exact hres (resultant_eq_zero_iff.mpr ⟨hnotboth, h⟩)

/-- The residue-field coprimality test excludes common roots at every point of
the field receiving the injective map. The field may be an algebraic closure. -/
theorem no_common_root_of_good_reduction
    (hcoprime : IsCoprime (f.map reduction) (g.map reduction)) (x : K) :
    ¬ ((f.map embedding).IsRoot x ∧ (g.map embedding).IsRoot x) := by
  obtain ⟨a, b, hab⟩ := isCoprime_of_good_reduction reduction embedding hinj f g hf hg hcoprime
  rintro ⟨ha, hb⟩
  have heval := congrArg (fun p : K[X] => p.eval x) hab
  simp [Polynomial.IsRoot.def.mp ha, Polynomial.IsRoot.def.mp hb] at heval

end GoodReduction

section CriticalValues

variable {R S : Type*} [CommRing R] [CommRing S]

/-- `Res_s(f'(s), T - f(s))`, with `T` the variable of the coefficient ring. -/
noncomputable def criticalValuePolynomial (f : R[X]) : R[X] :=
  (f.derivative.map C).resultant (C (X : R[X]) - f.map C)

/-- Reduction of the critical-value resultant can be computed in the residue
ring when reduction preserves the degrees in `s` of both inputs. -/
theorem criticalValuePolynomial_map (f : R[X]) (reduction : R →+* S)
    (hderivative : (((f.map reduction).derivative).map C).natDegree =
      (f.derivative.map C).natDegree)
    (hpolynomial : (C (X : S[X]) - (f.map reduction).map C).natDegree =
      (C (X : R[X]) - f.map C).natDegree) :
    (criticalValuePolynomial f).map reduction = criticalValuePolynomial (f.map reduction) := by
  have hfirst : (f.derivative.map C).map (mapRingHom reduction) = (f.map reduction).derivative.map C := by
    rw [derivative_map, map_map, map_map, mapRingHom_comp_C]
  have hsecond : (C (X : R[X]) - f.map C).map (mapRingHom reduction) =
      C (X : S[X]) - (f.map reduction).map C := by
    rw [Polynomial.map_sub, map_C, map_map, mapRingHom_comp_C, map_map]
    simp
  change mapRingHom reduction (criticalValuePolynomial f) = _
  unfold criticalValuePolynomial
  rw [← resultant_map_map, hfirst, hsecond, hderivative, hpolynomial]

private theorem natDegree_C_sub_map_of_pos (f : R[X]) (embedding : R →+* S)
    (hinj : Function.Injective embedding) (t : S) (hf : 0 < f.natDegree) :
    (C t - f.map embedding).natDegree = f.natDegree := by
  rw [natDegree_sub_eq_right_of_natDegree_lt]
  · exact natDegree_map_eq_of_injective hinj f
  · simpa only [natDegree_C, natDegree_map_eq_of_injective hinj] using hf

/-- Evaluating the critical-value polynomial at `t` gives the specialized
resultant. Nonconstancy guarantees the second input retains its degree. -/
theorem eval₂_criticalValuePolynomial (f : R[X]) (embedding : R →+* S)
    (hinj : Function.Injective embedding) (t : S) (hf : 0 < f.natDegree) :
    (criticalValuePolynomial f).eval₂ embedding t =
      (f.derivative.map embedding).resultant (C t - f.map embedding) := by
  have hcomp : (eval₂RingHom embedding t).comp (C : R →+* R[X]) = embedding := by
    ext x
    simp
  have hfirst : (f.derivative.map C).map (eval₂RingHom embedding t) = f.derivative.map embedding := by
    rw [map_map, hcomp]
  have hsecond : (C (X : R[X]) - f.map C).map (eval₂RingHom embedding t) = C t - f.map embedding := by
    rw [Polynomial.map_sub, map_C, map_map, hcomp]
    simp
  change eval₂RingHom embedding t (criticalValuePolynomial f) = _
  unfold criticalValuePolynomial
  rw [← resultant_map_map, hfirst, hsecond,
    natDegree_map_eq_of_injective C_injective, natDegree_map_eq_of_injective hinj,
    natDegree_C_sub_map_of_pos f C C_injective _ hf,
    natDegree_C_sub_map_of_pos f embedding hinj _ hf]

end CriticalValues

/-- Each critical value is a root of the nested resultant over any field
receiving an injective map from the coefficient ring. -/
theorem criticalValuePolynomial_vanishes_at_criticalValue {R K : Type*} [CommRing R] [Field K]
    (f : R[X]) (embedding : R →+* K) (hinj : Function.Injective embedding)
    (hf : 0 < f.natDegree) (x : K) (hx : (f.derivative.map embedding).IsRoot x) :
    (criticalValuePolynomial f).eval₂ embedding ((f.map embedding).eval x) = 0 := by
  rw [eval₂_criticalValuePolynomial f embedding hinj _ hf]
  apply resultant_eq_zero_iff.mpr
  constructor
  · right
    intro hzero
    have hdegree := natDegree_C_sub_map_of_pos f embedding hinj ((f.map embedding).eval x) hf
    rw [hzero, natDegree_zero] at hdegree
    omega
  · rintro ⟨a, b, hbezout⟩
    have heval := congrArg (fun p : K[X] => p.eval x) hbezout
    simp [Polynomial.IsRoot.def.mp hx] at heval

end Mumford.Cubic
