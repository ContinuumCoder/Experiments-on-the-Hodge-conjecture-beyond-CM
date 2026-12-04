import MumfordUpstream.CubicWitnessBranchLines
import Mumford.PolynomialQuotientRing

/-! On a certified line, the coefficient corrections give a genuine
polynomial family after clearing a common nowhere-zero denominator. -/

namespace MumfordUpstream.CubicAmbientTopology

open Set MvPolynomial Mumford.PolynomialQuotientsOn

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

variable {S : Set ℂ} (q : CubicBranchParameter)

private abbrev a := fun s : S => branchLineFromWitness q s.val

/-- Each chosen coefficient agrees with a rational function of the line
parameter whose denominator is nonzero at every tested parameter. -/
theorem branchLine_polynomialQuotient (f : polynomialQuotientRing (a (S := S) q)) :
    ∃ p r : Polynomial ℂ, ∀ s : S, r.eval s.val ≠ 0 ∧ f.val s = p.eval s.val / r.eval s.val := by
  obtain ⟨p, r, h⟩ := f.property
  exact ⟨branchLinePolynomial q p, branchLinePolynomial q r,
    fun s => by simpa only [eval_branchLinePolynomial] using h s⟩

set_option backward.isDefEq.respectTransparency true in
private theorem map_support_monomials {ι R S : Type*} [CommSemiring R] [CommSemiring S]
    (g : R →+* S) (F : MvPolynomial ι R) :
    F.map g = ∑ u ∈ F.support, monomial u (g (F.coeff u)) := by
  classical
  apply MvPolynomial.ext
  intro v
  simp only [coeff_map, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  by_cases hv : v ∈ F.support
  · rw [if_pos hv]
  · rw [if_neg hv, notMem_support_iff.mp hv, map_zero]

/-- Clearing denominators multiplies each actual fibre equation by a
nonzero scalar. In particular all its Newton faces are unchanged as
hypersurfaces in the coordinate torus. -/
theorem branchLine_clearDenominators {ι : Type*}
    (F : MvPolynomial ι (polynomialQuotientRing (a (S := S) q))) :
    ∃ (P : MvPolynomial ι (Polynomial ℂ)) (r : Polynomial ℂ), ∀ s : S,
      r.eval s.val ≠ 0 ∧ P.map (Polynomial.evalRingHom s.val) =
        C (r.eval s.val) * F.map (quotientEvaluation (a q) s) := by
  classical
  choose p d h using fun u : ι →₀ ℕ => branchLine_polynomialQuotient (S := S) q (F.coeff u)
  let r : Polynomial ℂ := ∏ u ∈ F.support, d u
  let P : MvPolynomial ι (Polynomial ℂ) := ∑ u ∈ F.support,
    monomial u (p u * ∏ v ∈ F.support.erase u, d v)
  refine ⟨P, r, fun s => ⟨?_, ?_⟩⟩
  · simpa only [r, Polynomial.eval_prod] using Finset.prod_ne_zero_iff.mpr (fun u _ => (h u s).1)
  · let evP := MvPolynomial.map (σ := ι) (Polynomial.evalRingHom s.val)
    let evF := MvPolynomial.map (σ := ι) (quotientEvaluation (a q) s)
    let L (u : ι →₀ ℕ) := monomial u (p u * ∏ v ∈ F.support.erase u, d v)
    let R (u : ι →₀ ℕ) : MvPolynomial ι ℂ :=
      monomial u (quotientEvaluation (a q) s (F.coeff u))
    have hF : evF F = ∑ u ∈ F.support, R u :=
      map_support_monomials (quotientEvaluation (a q) s) F
    have hTerm (u : ι →₀ ℕ) (hu : u ∈ F.support) :
        evP (L u) = C (r.eval s.val) * R u := by
      change (MvPolynomial.map (Polynomial.evalRingHom s.val)) (L u) =
        C (r.eval s.val) * R u
      dsimp only [L, R]
      rw [map_monomial, C_mul_monomial]
      apply congrArg (monomial u)
      have hr : r.eval s.val =
          (d u).eval s.val * ∏ v ∈ F.support.erase u, (d v).eval s.val := by
        unfold r
        rw [← Finset.mul_prod_erase F.support d hu, Polynomial.eval_mul, Polynomial.eval_prod]
      change (p u * ∏ v ∈ F.support.erase u, d v).eval s.val =
        r.eval s.val * quotientEvaluation (a q) s (F.coeff u)
      rw [hr, Polynomial.eval_mul, Polynomial.eval_prod, quotientEvaluation_apply, (h u s).2]
      field_simp [(h u s).1]
    change evP P = C (r.eval s.val) * evF F
    calc
      _ = ∑ u ∈ F.support, evP (L u) := map_sum evP L F.support
      _ = ∑ u ∈ F.support, C (r.eval s.val) * R u := Finset.sum_congr rfl hTerm
      _ = _ := by rw [← Finset.mul_sum, ← hF]

#print axioms branchLine_clearDenominators

end

end MumfordUpstream.CubicAmbientTopology

