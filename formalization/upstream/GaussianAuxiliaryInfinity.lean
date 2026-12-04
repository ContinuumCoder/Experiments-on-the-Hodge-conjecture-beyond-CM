import MumfordUpstream.GaussianAuxiliaryCurves

/-! The two auxiliary Gaussian factors on their native reciprocal charts. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open Polynomial AlgebraicGeometry
open OAI.PiExponent.CurveZeroPole OAI.PiExponent.CurveNormalizationModel

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
set_option linter.style.haveILetI false

private theorem parameter_ne_zero (b : AuxiliaryCurve) : parameter b ≠ 0 := by
  intro h
  apply parameter_transcendental b
  rw [h]
  exact isAlgebraic_zero

private abbrev inverseParameter (b : AuxiliaryCurve) : CurveField b := (parameter b)⁻¹

private theorem inverseParameter_transcendental (b : AuxiliaryCurve) : Transcendental ℂ (inverseParameter b) :=
  transcendental_inverse (parameter b) (parameter_transcendental b)

abbrev AuxiliaryReciprocalRing (b : AuxiliaryCurve) := parameterChart (inverseParameter b)
  (inverseParameter_transcendental b)

abbrev reciprocalCoordinate (b : AuxiliaryCurve) : AuxiliaryReciprocalRing b :=
  algebraMap ℂ[X] (AuxiliaryReciprocalRing b) X

private def reciprocalSquareRoot (b : AuxiliaryCurve) (a : CurveField b) (G : ℂ[X])
    (h : a ^ 2 = Polynomial.aeval (inverseParameter b) G) : AuxiliaryReciprocalRing b := by
  letI := parameterPolynomialAlgebra (inverseParameter b) (inverseParameter_transcendental b)
  refine ⟨a, ?_⟩
  refine ⟨X ^ 2 - C G, monic_X_pow_sub_C _ (by decide), ?_⟩
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, parameterPolynomialAlgebra_map, h, sub_self]

/-- The second elliptic factor `(s−1)/u² = u²/s` is represented by
this element of the actual reciprocal coordinate ring. -/
def gaussianAuxInfinityFactor : AuxiliaryReciprocalRing .E_g :=
  reciprocalSquareRoot .E_g (root .E_g ^ 2 / parameter .E_g) (1 - X) (by
    have hs := parameter_ne_zero .E_g
    rw [map_sub, map_one, Polynomial.aeval_X, div_pow, ← pow_mul,
      show (2 : ℕ) * 2 = 4 by decide, gaussianNormalizedEquation]
    change (parameter .E_g * (parameter .E_g - 1)) / parameter .E_g ^ 2 = 1 - (parameter .E_g)⁻¹
    field_simp [hs])

theorem gaussianAuxInfinityFactor_val :
    (gaussianAuxInfinityFactor : CurveField .E_g) = root .E_g ^ 2 / parameter .E_g := rfl

theorem gaussianAuxInfinityFactor_sq : gaussianAuxInfinityFactor ^ 2 = 1 - reciprocalCoordinate .E_g := by
  letI := parameterPolynomialAlgebra (inverseParameter .E_g) (inverseParameter_transcendental .E_g)
  apply Subtype.ext
  change (root .E_g ^ 2 / parameter .E_g) ^ 2 = 1 - algebraMap ℂ[X] (CurveField .E_g) X
  rw [parameterPolynomialAlgebra_map, Polynomial.aeval_X, div_pow, ← pow_mul,
    show (2 : ℕ) * 2 = 4 by decide, gaussianNormalizedEquation]
  change (parameter .E_g * (parameter .E_g - 1)) / parameter .E_g ^ 2 = 1 - (parameter .E_g)⁻¹
  field_simp [parameter_ne_zero .E_g]

private abbrev isUnitInLocalRing {R : Type} [CommRing R] (p : PrimeSpectrum R) (x : R) : Prop :=
  IsUnit (algebraMap R (Localization.AtPrime p.asIdeal) x)

private theorem isUnitInLocalRing_of_not_mem {R : Type} [CommRing R] (p : PrimeSpectrum R) {x : R}
    (h : x ∉ p.asIdeal) : isUnitInLocalRing p x :=
  IsLocalization.map_units (Localization.AtPrime p.asIdeal) (⟨x,h⟩ : p.asIdeal.primeCompl)

/-- At every prime above the actual reciprocal origin the second elliptic
factor is a unit, including both points of the ramified fibre. -/
theorem gaussianAuxInfinityFactor_local_unit (p : PrimeSpectrum (AuxiliaryReciprocalRing .E_g))
    (hp : reciprocalCoordinate .E_g ∈ p.asIdeal) :
    isUnitInLocalRing p gaussianAuxInfinityFactor := by
  have h : gaussianAuxInfinityFactor ∉ p.asIdeal := by
    intro h
    have hsq := p.asIdeal.pow_mem_of_mem h 2 (by decide)
    rw [gaussianAuxInfinityFactor_sq] at hsq
    have h₁ : 1 ∈ p.asIdeal := by
      simpa only [sub_add_cancel] using p.asIdeal.add_mem hsq hp
    exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h₁)
  exact isUnitInLocalRing_of_not_mem p h

/-- At infinity on the first elliptic curve the regular root is `y₀/x₀²`. -/
def ellipticInfinityRoot : AuxiliaryReciprocalRing .E₀ :=
  reciprocalSquareRoot .E₀ (root .E₀ / parameter .E₀ ^ 2) (X ^ 3 + X) (by
    rw [map_add, map_pow, Polynomial.aeval_X, div_pow, ellipticEquation]
    change (parameter .E₀ ^ 3 + parameter .E₀) / (parameter .E₀ ^ 2) ^ 2 =
      (parameter .E₀)⁻¹ ^ 3 + (parameter .E₀)⁻¹
    field_simp [parameter_ne_zero .E₀]
    ring)

theorem ellipticInfinityRoot_val :
    (ellipticInfinityRoot : CurveField .E₀) = root .E₀ / parameter .E₀ ^ 2 := rfl

theorem ellipticInfinityRoot_sq : ellipticInfinityRoot ^ 2 =
    reciprocalCoordinate .E₀ * (reciprocalCoordinate .E₀ ^ 2 + 1) := by
  letI := parameterPolynomialAlgebra (inverseParameter .E₀) (inverseParameter_transcendental .E₀)
  apply Subtype.ext
  change (root .E₀ / parameter .E₀ ^ 2) ^ 2 = (algebraMap ℂ[X] (CurveField .E₀) X) *
    ((algebraMap ℂ[X] (CurveField .E₀) X) ^ 2 + 1)
  rw [parameterPolynomialAlgebra_map, Polynomial.aeval_X, div_pow, ellipticEquation]
  change (parameter .E₀ ^ 3 + parameter .E₀) / (parameter .E₀ ^ 2) ^ 2 =
    (parameter .E₀)⁻¹ * ((parameter .E₀)⁻¹ ^ 2 + 1)
  field_simp [parameter_ne_zero .E₀]
  ring

#print axioms gaussianAuxInfinityFactor_local_unit
#print axioms ellipticInfinityRoot_sq

end

end MumfordUpstream.GaussianAuxiliaryCurves
