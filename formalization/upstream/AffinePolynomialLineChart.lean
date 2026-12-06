import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.RingHom.Etale

/-! Polynomial coordinates over an open of the parameter line. -/

namespace MumfordUpstream

open MvPolynomial

noncomputable section

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {K : Type} [Field K] (τ : Type) (d : Polynomial K)

private def splitLineCoordinates : MvPolynomial (τ ⊕ Unit) K ≃ₐ[K] MvPolynomial τ (Polynomial K) :=
  (sumAlgEquiv K τ Unit).trans (mapAlgEquiv τ (uniqueAlgEquiv K Unit))

/-- The polynomial model with one distinguished parameter coordinate, restricted
to the principal open `D(d)` of that parameter. -/
def polynomialLineCoordinateMap : MvPolynomial (τ ⊕ Unit) K →+* MvPolynomial τ (Localization.Away d) :=
  (MvPolynomial.map (algebraMap (Polynomial K) (Localization.Away d))).comp (splitLineCoordinates (K := K) τ).toRingHom

@[simp] theorem polynomialLineCoordinateMap_X_left (i : τ) :
    polynomialLineCoordinateMap τ d (X (.inl i)) = X i := by
  simp [polynomialLineCoordinateMap,splitLineCoordinates]

@[simp] theorem polynomialLineCoordinateMap_X_parameter :
    polynomialLineCoordinateMap τ d (X (.inr Unit.unit)) =
      C (algebraMap (Polynomial K) (Localization.Away d) Polynomial.X) := by
  simp [polynomialLineCoordinateMap,splitLineCoordinates]

@[simp] theorem polynomialLineCoordinateMap_C (c : K) :
    polynomialLineCoordinateMap τ d (C c) = C (algebraMap K (Localization.Away d) c) := by
  simp [polynomialLineCoordinateMap,splitLineCoordinates, IsScalarTower.algebraMap_apply K (Polynomial K) (Localization.Away d)]

theorem polynomialLineCoordinateMap_etale : (polynomialLineCoordinateMap τ d).Etale := by
  have hp : (Submonoid.powers d).map (C (σ := τ)) = Submonoid.powers (C (σ := τ) d) :=
    Submonoid.map_powers C d
  let : IsLocalization.Away (C (σ := τ) d) (MvPolynomial τ (Localization.Away d)) := by
    change IsLocalization (Submonoid.powers (C (σ := τ) d)) _
    rw [← hp]
    exact MvPolynomial.isLocalization (Submonoid.powers d) (Localization.Away d)
  have h : (MvPolynomial.map (σ := τ) (algebraMap (Polynomial K) (Localization.Away d))).Etale := by
    let : Algebra.Etale (MvPolynomial τ (Polynomial K)) (MvPolynomial τ (Localization.Away d)) :=
      Algebra.Etale.of_isLocalizationAway (C (σ := τ) d)
    exact (RingHom.etale_algebraMap (R := MvPolynomial τ (Polynomial K))
      (S := MvPolynomial τ (Localization.Away d))).mpr inferInstance
  have h₀ : (splitLineCoordinates (K := K) τ).toRingHom.Etale :=
    RingHom.Etale.of_bijective (splitLineCoordinates (K := K) τ).bijective
  exact RingHom.Etale.stableUnderComposition _ _ h₀ h

#print axioms polynomialLineCoordinateMap_etale
#print axioms polynomialLineCoordinateMap_X_parameter

end
end MumfordUpstream
