import Mumford.CubicParameterTorus
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! The affine orbit on each of the three exceptional facets is a
principal localization of a three-dimensional algebraic torus. -/

namespace Mumford.Cubic.Toric

open MvPolynomial
open scoped Polynomial LaurentPolynomial

noncomputable section

set_option maxHeartbeats 2300000

local instance : IsDomain ParameterTorus := finiteTorus_isDomain 3
local instance : Algebra ParameterPolynomial ParameterTorus := parameterPolynomialToTorus.toAlgebra

private def axisValue {R : Type*} [CommRing R] (r : ℂ →+* R) (f : ℂ[X]) (x : R) : R :=
  r (f.coeff 1) * x + r (f.coeff 2) * x ^ 2 + r (f.coeff 3) * x ^ 3 + r (f.coeff 4) * x ^ 4

private theorem map_axisValue {R S : Type*} [CommRing R] [CommRing S] (r : ℂ →+* R) (s : R →+* S)
    (f : ℂ[X]) (x : R) : s (axisValue r f x) = axisValue (s.comp r) f (s x) := by
  simp [axisValue, RingHom.comp_apply]

private def facetBasePolynomial (b : NewtonAxis) (δ : ℂ) (f : NewtonAxis → ℂ[X]) : ParameterPolynomial :=
  X 0 ^ 2 + C δ + axisValue C (f (exceptionalLowerAxes b).1) (X 1) +
    axisValue C (f (exceptionalLowerAxes b).2) (X 2)

private theorem facetBasePolynomial_ne_zero (b : NewtonAxis) (δ : ℂ) (f : NewtonAxis → ℂ[X]) :
    facetBasePolynomial b δ f ≠ 0 := by
  intro hz
  have he (z : ℂ) : eval ![z, 1, 1] (facetBasePolynomial b δ f) =
      z ^ 2 + δ + axisValue (RingHom.id ℂ) (f (exceptionalLowerAxes b).1) 1 +
        axisValue (RingHom.id ℂ) (f (exceptionalLowerAxes b).2) 1 := by
    simp [facetBasePolynomial, axisValue]
  have h₁ := congrArg (eval ![1, 1, 1]) hz
  have h₂ := congrArg (eval ![2, 1, 1]) hz
  rw [he 1, map_zero] at h₁
  rw [he 2, map_zero] at h₂
  have h : (3 : ℂ) = 0 := by linear_combination h₂ - h₁
  norm_num at h

private def facetLeading (κ : ℂ) : ParameterTorus :=
  algebraMap ℂ ParameterTorus κ * (facetParameterCoordinate 1 * facetParameterCoordinate 2)

private theorem facetLeading_isUnit (κ : ℂ) (hκ : κ ≠ 0) : IsUnit (facetLeading κ) :=
  ((isUnit_iff_ne_zero.mpr hκ).map (algebraMap ℂ ParameterTorus)).mul
    ((laurentMonomial_isUnit _).mul (laurentMonomial_isUnit _))

private theorem map_facetBase_ne_zero (b : NewtonAxis) (δ : ℂ) (f : NewtonAxis → ℂ[X]) :
    parameterPolynomialToTorus (facetBasePolynomial b δ f) ≠ 0 := by
  let := parameterTorus_isLocalization
  let p := parameterTorusDenominator
  have hp : p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => X_ne_zero i)
  exact (map_ne_zero_iff _ (IsLocalization.injective ParameterTorus
    (powers_le_nonZeroDivisors_of_noZeroDivisors hp))).2 (facetBasePolynomial_ne_zero b δ f)

private theorem facetFace_normal (b : NewtonAxis) (κ δ : ℂ) (f : NewtonAxis → ℂ[X]) :
    facetFaceLaurentMap b (exceptionalInitialAtRay κ δ f (exceptionalFacetRay b)) =
      LaurentPolynomial.C (facetLeading κ) * LaurentPolynomial.T 1 +
        LaurentPolynomial.C (parameterPolynomialToTorus (facetBasePolynomial b δ f)) := by
  rw [facetRay_eq b]
  have hz := facetFaceLaurentMap_lowCoordinates b 0
  have hu := facetFaceLaurentMap_lowCoordinates b 1
  have hv := facetFaceLaurentMap_lowCoordinates b 2
  change facetFaceLaurentMap b (X NewtonVariable.z) = _ at hz
  change facetFaceLaurentMap b (X (exceptionalLowerAxes b).1.coordinate) = _ at hu
  change facetFaceLaurentMap b (X (exceptionalLowerAxes b).2.coordinate) = _ at hv
  have hqu := facetFaceLaurentMap_axisQuartic b 0 (f (exceptionalLowerAxes b).1)
  have hqv := facetFaceLaurentMap_axisQuartic b 1 (f (exceptionalLowerAxes b).2)
  have hh := (facetFaceLaurentMap_pivots b).2
  dsimp at hqu hqv
  simp only [cubicFaceMonomial, facetBasePolynomial, facetLeading, axisValue, map_add, map_mul,
    map_pow, facetFaceLaurentMap_C, parameterPolynomialToTorus_C, parameterPolynomialToTorus_X,
    hz, (facetFaceLaurentMap_pivots b).1, one_pow, mul_one, hqu, hqv]
  have hc (d : ℂ) : (AddMonoidAlgebra.single 0 d : ParameterTorus) =
      algebraMap ℂ ParameterTorus d := rfl
  simp only [hc, facetParameterCoordinate]
  cases b <;> simp only [exceptionalLowerAxes, NewtonAxis.coordinate] at hu hv hh ⊢ <;>
    rw [hu, hv, hh] <;> ring

def facetRoot (b : NewtonAxis) (κ δ : ℂ) (hκ : κ ≠ 0) (f : NewtonAxis → ℂ[X]) :
    ParameterTorus := -(↑(facetLeading_isUnit κ hκ).unit⁻¹ : ParameterTorus) *
      parameterPolynomialToTorus (facetBasePolynomial b δ f)

private theorem facetRoot_ne_zero (b : NewtonAxis) (κ δ : ℂ) (hκ : κ ≠ 0) (f : NewtonAxis → ℂ[X]) :
    facetRoot b κ δ hκ f ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr (Units.ne_zero _)) (map_facetBase_ne_zero b δ f)

/-- The quotient by the actual Newton facet equation is obtained by
solving its high-weight coordinate in the torus. -/
def facetFaceRingEquiv (b : NewtonAxis) (κ δ : ℂ) (hκ : κ ≠ 0) (f : NewtonAxis → ℂ[X]) :
    (LaurentPolynomial ParameterTorus ⧸ Ideal.span
      {facetFaceLaurentMap b (exceptionalInitialAtRay κ δ f (exceptionalFacetRay b))}) ≃+*
      Localization.Away (facetRoot b κ δ hκ f) := by
  let u := (facetLeading_isUnit κ hκ).unit
  let c := facetRoot b κ δ hκ f
  let p : Polynomial ParameterTorus := Polynomial.X - Polynomial.C c
  have he : facetFaceLaurentMap b (exceptionalInitialAtRay κ δ f (exceptionalFacetRay b)) =
      p.toLaurent * LaurentPolynomial.C (u : ParameterTorus) := by
    rw [facetFace_normal]
    simp only [p, map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C]
    have h₀ : (↑u : ParameterTorus) = facetLeading κ := (facetLeading_isUnit κ hκ).unit_spec
    have h₁ : c * (↑u : ParameterTorus) = -parameterPolynomialToTorus (facetBasePolynomial b δ f) := by
      change (-(↑u⁻¹ : ParameterTorus) * _) * ↑u = _
      rw [mul_right_comm, neg_mul, Units.inv_mul, neg_one_mul]
    rw [sub_mul, ← map_mul, h₁, map_neg, sub_neg_eq_add, h₀, mul_comm (LaurentPolynomial.T 1)]
  have hI : (Ideal.span {facetFaceLaurentMap b (exceptionalInitialAtRay κ δ f (exceptionalFacetRay b))} :
        Ideal (LaurentPolynomial ParameterTorus)) = Ideal.span {p.toLaurent} := by
    rw [he, Ideal.span_singleton_mul_right_unit ((u.isUnit).map LaurentPolynomial.C)]
  exact (Ideal.quotEquivOfEq hI).trans (linearLaurentQuotientEquivAway c (facetRoot_ne_zero b κ δ hκ f))

#print axioms facetFaceRingEquiv

abbrev StrictFacetOrbit (a : Fin 29) (i : Fin 5) (F : MvPolynomial NewtonVariable ℂ) :=
  AddMonoidAlgebra ℂ ({j : Fin 5 // j ≠ i} → ℤ) ⧸
    Ideal.span {toOrbitLaurent i (strictPolynomial a F)}

/-- On every maximal chart containing this facet, the actual strict
transform has the same principal localization as its open orbit. -/
def strictFacetOrbitEquiv (a : Fin 29) (i : Fin 5) (b : NewtonAxis)
    (h : (chart a).point i = exceptionalFacetRay b) (κ δ : ℂ) (f : NewtonAxis → ℂ[X])
    (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f) (G : MvPolynomial NewtonVariable ℂ)
    (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ j, d j) :
    StrictFacetOrbit a i (normalizedLocalPolynomial κ δ f + G) ≃+*
      Localization.Away (facetRoot b κ δ hκ f) := by
  let e := chartFacetRingEquiv a i b h
  let I := Ideal.span {toOrbitLaurent i (strictPolynomial a (normalizedLocalPolynomial κ δ f + G))}
  let J := Ideal.span {facetFaceLaurentMap b (exceptionalInitialAtRay κ δ f (exceptionalFacetRay b))}
  have ht' : 5 ≤ ((chart a).point i).val := by
    rw [h]
    cases b <;> decide
  have hI : J = I.map e.toRingHom := by
    dsimp only [I, J]
    rw [Ideal.map_span, Set.image_singleton]
    change _ = Ideal.span {e (toOrbitLaurent i (strictPolynomial a (normalizedLocalPolynomial κ δ f + G)))}
    rw [strictOrbitLaurent_eq_normalizedFace κ δ f hκ ht G hG a i ht', map_mul]
    rw [show ∀ F, e (faceOrbitHom a i ht' F) = facetFaceLaurentMap b F from
      chartFacetRingEquiv_face a i b h ht']
    rw [h]
    symm
    apply Ideal.span_singleton_mul_left_unit
    exact (laurentMonomial_isUnit _).map e.toRingHom
  exact (Ideal.quotientEquiv I J e hI).trans (facetFaceRingEquiv b κ δ hκ f)

/-- A nonempty principal open of the parameter torus has the rational
function field of its affine coordinate space. -/
def parameterAwayFractionField (c : ParameterTorus) (hc : c ≠ 0) :
    FractionRing (Localization.Away c) ≃+* FractionRing ParameterPolynomial := by
  let R := ParameterPolynomial
  let K := FractionRing R
  let T := ParameterTorus
  let A := Localization.Away c
  let : IsDomain A := IsLocalization.Away.isDomain (S := A) hc
  let : IsLocalization.Away parameterTorusDenominator T := parameterTorus_isLocalization
  have hp : parameterTorusDenominator ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => X_ne_zero i)
  letI : Algebra T K := (IsLocalization.Away.lift (S := T) (g := algebraMap R K) parameterTorusDenominator
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 hp))).toAlgebra
  letI : IsScalarTower R T K := IsScalarTower.of_algebraMap_eq' (by
    symm
    exact IsLocalization.Away.lift_comp _ _)
  let : IsFractionRing T K := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (.powers parameterTorusDenominator) T K
  letI : Algebra A K := (IsLocalization.Away.lift (S := A) (g := algebraMap T K) c
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective T K)).2 hc))).toAlgebra
  letI : IsScalarTower T A K := IsScalarTower.of_algebraMap_eq' (by
    symm
    exact IsLocalization.Away.lift_comp _ _)
  let : IsFractionRing A K := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (.powers c) A K
  exact (IsLocalization.algEquiv (nonZeroDivisors A) (FractionRing A) K).toRingEquiv

/-- The strict exceptional facet orbit is integral and its function
field is purely transcendental of degree three. -/
theorem strictFacetOrbit_fractionField (a : Fin 29) (i : Fin 5) (b : NewtonAxis)
    (h : (chart a).point i = exceptionalFacetRay b) (κ δ : ℂ) (f : NewtonAxis → ℂ[X])
    (hκ : κ ≠ 0) (ht : QuarticFaceTests δ f) (G : MvPolynomial NewtonVariable ℂ)
    (hG : ∀ d ∈ G.support, d .z = 0 ∧ 5 ≤ ∑ j, d j) :
    IsDomain (StrictFacetOrbit a i (normalizedLocalPolynomial κ δ f + G)) ∧
      Nonempty (FractionRing (StrictFacetOrbit a i (normalizedLocalPolynomial κ δ f + G)) ≃+*
        FractionRing ParameterPolynomial) := by
  let A := StrictFacetOrbit a i (normalizedLocalPolynomial κ δ f + G)
  let c := facetRoot b κ δ hκ f
  let B := Localization.Away c
  let : IsDomain B := IsLocalization.Away.isDomain (S := B) (facetRoot_ne_zero b κ δ hκ f)
  let e : A ≃+* B := strictFacetOrbitEquiv a i b h κ δ f hκ ht G hG
  let : IsDomain A := e.injective.isDomain e.toRingHom
  exact ⟨inferInstance, ⟨(IsFractionRing.ringEquivOfRingEquiv (K := FractionRing A) (L := FractionRing B) e).trans
    (parameterAwayFractionField c (facetRoot_ne_zero b κ δ hκ f))⟩⟩

#print axioms strictFacetOrbitEquiv
#print axioms strictFacetOrbit_fractionField

end
end Mumford.Cubic.Toric
