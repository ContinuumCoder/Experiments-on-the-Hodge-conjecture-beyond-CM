import MumfordUpstream.CubicCertifiedRelativeToric
import Mathlib.Algebra.MvPolynomial.Funext

/-! Relative monomial charts and their transverse coordinates over the parameter ring. -/

namespace MumfordUpstream.CubicAmbientTopology

open MvPolynomial Mumford.Cubic Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section

set_option maxHeartbeats 3500000

variable {R : Type*} [CommRing R]

def relativeStrictPolynomial (a : Fin 29) (F : MvPolynomial NewtonVariable R) : MvPolynomial (Fin 5) R :=
  ∑ d ∈ F.support, monomial (strictPower a d) (F.coeff d)

theorem relativeStrictPolynomial_map (a : Fin 29) (F : MvPolynomial NewtonVariable R) (e : R →+* ℂ) :
    (relativeStrictPolynomial a F).map e = strictPolynomial a (F.map e) := by
  unfold relativeStrictPolynomial strictPolynomial
  simp only [map_sum,map_monomial,MvPolynomial.coeff_map]
  symm
  apply Finset.sum_subset (MvPolynomial.support_map_subset e F)
  intro d _ hd
  have h : e (F.coeff d) = 0 := by
    rw [← MvPolynomial.coeff_map]
    exact not_not.mp (fun hn => hd (MvPolynomial.mem_support_iff.mpr hn))
  simp [h]

def relativeToricMap (a : Fin 29) : MvPolynomial NewtonVariable R →ₐ[R] MvPolynomial (Fin 5) R :=
  aeval fun j => ∏ i, X i ^ naturalWeight ((chart a).point i) j

theorem eval_map_relativeToricMap (a : Fin 29) (F : MvPolynomial NewtonVariable R) (e : R →+* ℂ)
    (y : Fin 5 → ℂ) :
    eval y ((relativeToricMap a F).map e) = eval (monomialMap a y) (F.map e) := by
  have h : ((eval y).comp (MvPolynomial.map e)).comp (relativeToricMap a).toRingHom =
      (eval (monomialMap a y)).comp (MvPolynomial.map e) := by
    apply MvPolynomial.ringHom_ext <;> intro i
    · simp [relativeToricMap]
    · simp [relativeToricMap,monomialMap]
  exact RingHom.congr_fun h F

def relativeToricExceptionalMonomial (a : Fin 29) : MvPolynomial (Fin 5) R :=
  ∏ i, X i ^ minimumExponent a i

private def relativeChartPointIdeal (e : R →+* ℂ) (y : Fin 5 → ℂ) : Ideal (MvPolynomial (Fin 5) R) :=
  RingHom.ker ((eval y).comp (MvPolynomial.map e))

private instance relativeChartPointIdeal_isPrime (e : R →+* ℂ) (y : Fin 5 → ℂ) :
    (relativeChartPointIdeal e y).IsPrime := RingHom.ker_isPrime _

/-- An étale map over the parameter ring through the given fibre point.
Variables give the strict transform equation and the coordinate divisors
passing through the point. -/
def RelativeEtaleBoundaryCoordinates (e : R →+* ℂ) (y : Fin 5 → ℂ) (P : MvPolynomial (Fin 5) R) : Prop :=
  ∃ (i : Fin 5) (_ : y i ≠ 0)
    (f : DifferentialHypersurfaceNeighborhood.Construction.derivationNeighborhood (pderiv i) P)
    (n : ℕ)
    (φ : MvPolynomial (Fin n ⊕ Option ↥(vanishingCoordinates y)) R →+* Localization.Away f)
    (η : Localization.Away f →+* (relativeChartPointIdeal e y).ResidueField),
    φ.Etale ∧
    (∀ r : R, φ (C r) = algebraMap R (Localization.Away f) r) ∧
    φ (X (Sum.inr none)) = algebraMap (MvPolynomial (Fin 5) R) (Localization.Away f) P ∧
    (∀ j : ↥(vanishingCoordinates y),
      φ (X (Sum.inr (some j))) = algebraMap (MvPolynomial (Fin 5) R) (Localization.Away f) (X j.val)) ∧
    ∀ p : MvPolynomial (Fin 5) R,
      η (algebraMap (MvPolynomial (Fin 5) R) (Localization.Away f) p) =
        algebraMap (MvPolynomial (Fin 5) R) _ p

theorem relativeEtaleBoundaryCoordinates_of_specialized_transverse (e : R →+* ℂ) (y : Fin 5 → ℂ)
    (P : MvPolynomial (Fin 5) R) (i : Fin 5) (hi : y i ≠ 0) (hP : eval y (pderiv i (P.map e)) ≠ 0) :
    RelativeEtaleBoundaryCoordinates e y P := by
  classical
  let B := ↥(vanishingCoordinates y)
  have hD (j k : B) : pderiv j.val (X k.val : MvPolynomial (Fin 5) R) = if j = k then 1 else 0 := by
    by_cases h : j = k
    · subst k
      simp
    · simpa only [if_neg h] using (pderiv_X_of_ne (R := R) (fun he => h ((Subtype.ext he).symm)))
  have hEw (j : B) : pderiv i (X j.val : MvPolynomial (Fin 5) R) = 0 :=
    pderiv_X_of_ne (fun h => hi ((mem_vanishingCoordinates y i).mp (h ▸ j.property)))
  have hq : pderiv i P ∉ relativeChartPointIdeal e y := by
    intro h
    apply hP
    rw [pderiv_map]
    exact RingHom.mem_ker.mp h
  obtain ⟨f,n,φ,η,h⟩ :=
    TransverseCoordinatesAtPoint.Construction.exists_boundary_preserving_transverse_coordinates_at_point
      (fun j : B => pderiv j.val) (fun j : B => X j.val) (pderiv i) P hD hEw (relativeChartPointIdeal e y) hq
  exact ⟨i,hi,f,n,φ,η,h⟩

#print axioms relativeStrictPolynomial_map
#print axioms eval_map_relativeToricMap
#print axioms relativeEtaleBoundaryCoordinates_of_specialized_transverse

end
end MumfordUpstream.CubicAmbientTopology
