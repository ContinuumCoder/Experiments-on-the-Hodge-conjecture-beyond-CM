import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! An integral basis for a monic adjoining polynomial with unit derivative. -/

namespace Mumford.MonicUnitDerivativeNormalization

open Polynomial Algebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

section

variable {R K : Type*} [CommRing R] [Field K]
variable [Algebra R K] [IsFractionRing R K]
variable (f : R[X])

abbrev fractionPolynomial := f.map (algebraMap R K)

/-- Base change along the fraction field preserves the adjoined root. -/
def toFractionAdjoinRoot : AdjoinRoot f →ₐ[R] AdjoinRoot (fractionPolynomial (K := K) f) :=
  AdjoinRoot.mapAlgHom (Algebra.ofId R K) f _ (dvd_refl _)

omit [IsFractionRing R K] in
theorem toFractionAdjoinRoot_mk (q : R[X]) :
    toFractionAdjoinRoot (K := K) f (AdjoinRoot.mk f q) =
      AdjoinRoot.mk (fractionPolynomial (K := K) f) (q.map (algebraMap R K)) := by
  have h : (toFractionAdjoinRoot (K := K) f).toRingHom.comp (AdjoinRoot.mk f) =
      (AdjoinRoot.mk (fractionPolynomial (K := K) f)).comp (mapRingHom (algebraMap R K)) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [toFractionAdjoinRoot, AdjoinRoot.mk_C]
    · change toFractionAdjoinRoot (K := K) f (AdjoinRoot.root f) =
        AdjoinRoot.mk (fractionPolynomial (K := K) f) (X.map (algebraMap R K))
      rw [map_X, AdjoinRoot.mk_X]
      exact AdjoinRoot.map_root _ _ _ (dvd_refl _)
  exact RingHom.congr_fun h q

private theorem toFractionAdjoinRoot_injective (hf : f.Monic) :
    Function.Injective (toFractionAdjoinRoot (K := K) f) := by
  apply (injective_iff_map_eq_zero (toFractionAdjoinRoot (K := K) f)).mpr
  intro x hx
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [toFractionAdjoinRoot_mk, AdjoinRoot.mk_eq_zero] at hx
  rw [AdjoinRoot.mk_eq_zero, ← modByMonic_eq_zero_iff_dvd hf]
  apply Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)
  rw [Polynomial.map_zero, map_modByMonic _ hf]
  exact (modByMonic_eq_zero_iff_dvd (hf.map _)).mpr hx

private theorem integral_mem_range [IsIntegrallyClosed R] (hf : f.Monic)
    (hu : IsUnit (AdjoinRoot.mk f f.derivative)) {x : AdjoinRoot (fractionPolynomial (K := K) f)}
    (hx : IsIntegral R x) : ∃ y, toFractionAdjoinRoot (K := K) f y = x := by
  let g := fractionPolynomial (K := K) f
  let φ : K[X] →ₐ[R] AdjoinRoot g := (AdjoinRoot.mkₐ g).restrictScalars R
  have hcoeff (i : ℕ) : IsIntegral R (g.coeff i) := by
    change IsIntegral R ((f.map (algebraMap R K)).coeff i)
    rw [coeff_map]
    exact isIntegral_algebraMap
  have hφ : Function.Surjective φ := AdjoinRoot.mk_surjective
  have hker : RingHom.ker φ.toRingHom = Ideal.span {g} := Ideal.mk_ker
  obtain ⟨q, hq, hqcoeff⟩ := exists_derivative_mul_eq_and_isIntegral_coeff hφ (hf.map _) hcoeff hker hx
  have hlift (i : ℕ) : ∃ a : R, algebraMap R K a = q.coeff i :=
    IsIntegrallyClosed.isIntegral_iff.mp (hqcoeff i)
  choose a ha using hlift
  let q' : R[X] := ∑ i ∈ q.support, monomial i (a i)
  have hq' : q'.map (algebraMap R K) = q := by
    simp_rw [q', Polynomial.map_sum, map_monomial, ha, ← as_sum_support]
  obtain ⟨u, hu⟩ := hu
  have hder : toFractionAdjoinRoot (K := K) f (u : AdjoinRoot f) = φ g.derivative := by
    rw [hu, toFractionAdjoinRoot_mk, ← derivative_map]
    rfl
  have himage : toFractionAdjoinRoot (K := K) f (AdjoinRoot.mk f q') = φ g.derivative * x := by
    rw [toFractionAdjoinRoot_mk, hq']
    exact hq.symm
  refine ⟨(↑u⁻¹ : AdjoinRoot f) * AdjoinRoot.mk f q', ?_⟩
  rw [map_mul, himage, ← hder, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

/-- With unit derivative, the explicit quotient is the whole integral closure. -/
def integralClosureEquiv [IsIntegrallyClosed R] (hf : f.Monic)
    (hu : IsUnit (AdjoinRoot.mk f f.derivative)) :
    AdjoinRoot f ≃ₐ[R] integralClosure R (AdjoinRoot (fractionPolynomial (K := K) f)) := by
  haveI := AdjoinRoot.isIntegral_of_monic hf
  let F := AlgHom.codRestrict (toFractionAdjoinRoot (K := K) f) _ fun y => by
    rw [mem_integralClosure_iff]
    exact (Algebra.IsIntegral.isIntegral y).map (toFractionAdjoinRoot (K := K) f)
  refine AlgEquiv.ofBijective F ⟨?_, ?_⟩
  · intro x y h
    exact toFractionAdjoinRoot_injective f hf (congrArg Subtype.val h)
  · intro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := integral_mem_range f hf hu hx
    exact ⟨y, Subtype.ext hy⟩

end

/-- The quotient also has the standard étale structure when its derivative is already a unit. -/
theorem etale_of_unit_derivative {R : Type*} [CommRing R] (f : R[X]) (hf : f.Monic)
    (hu : IsUnit (AdjoinRoot.mk f f.derivative)) : Algebra.Etale R (AdjoinRoot f) := by
  let P : StandardEtalePair R := ⟨f, hf, f.derivative, 1, 0, 1, by simp⟩
  let a := AdjoinRoot.mk f f.derivative
  let S := Localization.Away a
  let : IsLocalization.Away a (AdjoinRoot f) := IsLocalization.of_le_isUnit (by
    rintro _ ⟨j, rfl⟩
    exact hu.pow j)
  let e : S ≃ₐ[R] AdjoinRoot f :=
    (IsLocalization.algEquiv (.powers a) S (AdjoinRoot f)).restrictScalars R
  exact Algebra.Etale.of_equiv (P.equivAwayAdjoinRoot.trans e)

#print axioms integralClosureEquiv
#print axioms etale_of_unit_derivative

end

end Mumford.MonicUnitDerivativeNormalization
