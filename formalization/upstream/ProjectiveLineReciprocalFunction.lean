import MumfordUpstream.ProjectiveLineValuationStalks
import MumfordUpstream.PolynomialFibrePrincipalOpen
import OAI.AlgebraicGeometry.Divisors.LineBundles.FiniteAffine.PrincipalCoefficients
import OAI.NumberTheory.PiExponent.Geometry.ProjectiveLineReciprocal

/-! The projective line's rational parameter is regular on the finite
chart and its inverse is the regular parameter on the reciprocal chart. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory CommRingCat TopologicalSpace
open OAI.PiExponent.ProjectiveLine
open OAI.AlgebraicGeometry.Divisors.LineBundles
open RationalDivisorRestriction.BundleCycles RegularDivisor.BundleCycles
open GenericFieldComposition.BundleCycles
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

private abbrev A := Spec (.of ℂ[X])
private abbrev G := Spec (.of (LaurentPolynomial ℂ))
private abbrev P := projectiveLine ℂ

private local instance : IsIntegral P :=
  MumfordUpstream.ProjectiveLineValuationStalks.complexProjectiveLine_isIntegral

private abbrev coordinate := MumfordUpstream.PolynomialFibrePrincipalOpen.equation (k := ℂ) 0
private abbrev a := globalFunctionFieldElement A coordinate

private theorem specMap_appTop_coefficient {R S : CommRingCat} (f : R ⟶ S) (t : R) :
    (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv t) = (Scheme.ΓSpecIso S).inv (f t) := by
  apply (Scheme.ΓSpecIso S).commRingCatIsoToRingEquiv.injective
  change (Scheme.ΓSpecIso S).hom ((Spec.map f).appTop ((Scheme.ΓSpecIso R).inv t)) =
    (Scheme.ΓSpecIso S).hom ((Scheme.ΓSpecIso S).inv (f t))
  rw [Iso.inv_hom_id_apply]
  have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality f) ((Scheme.ΓSpecIso R).inv t)
  simpa only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] using h

private theorem open_pullback_coordinate_mul :
    openFunctionFieldMap (zeroChartOverlap ℂ) a *
      openFunctionFieldMap (infinityChartOverlap ℂ) a = 1 := by
  change openFunctionFieldMap (zeroChartOverlap ℂ) (A.germToFunctionField ⊤ coordinate) *
    openFunctionFieldMap (infinityChartOverlap ℂ) (A.germToFunctionField ⊤ coordinate) = 1
  rw [FiniteAffine.PrincipalCoefficients.BundleCycles.openFunctionFieldMap_globalSection,
    FiniteAffine.PrincipalCoefficients.BundleCycles.openFunctionFieldMap_globalSection, ← map_mul]
  change G.germToFunctionField ⊤ ((Spec.map (ofHom (zeroPolynomialMap ℂ))).appTop coordinate *
    (Spec.map (ofHom (infinityPolynomialMap ℂ))).appTop coordinate) = 1
  rw [show coordinate = (Scheme.ΓSpecIso (.of ℂ[X])).inv Polynomial.X by
      simp [coordinate, MumfordUpstream.PolynomialFibrePrincipalOpen.equation],
    specMap_appTop_coefficient, specMap_appTop_coefficient, ← map_mul]
  change G.germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of (LaurentPolynomial ℂ))).inv
    (zeroPolynomialMap ℂ Polynomial.X * infinityPolynomialMap ℂ Polynomial.X)) = 1
  rw [zeroPolynomialMap_X,
    infinityPolynomialMap_X, ← LaurentPolynomial.T_add]
  norm_num

private theorem openFunctionFieldMap_comp' {X Y Z : Scheme} [IsIntegral X] [IsIntegral Y]
    [IsIntegral Z] (i : X ⟶ Y) (j : Y ⟶ Z)
    [IsOpenImmersion i] [IsOpenImmersion j] :
    openFunctionFieldMap (i ≫ j) = openFunctionFieldMap j ≫ openFunctionFieldMap i :=
  genericFieldMap_comp i j (genericPoint_eq_of_isOpenImmersion i) (genericPoint_eq_of_isOpenImmersion j)

/-- The actual projective-line function has the expected rational
coordinate and reciprocal on its two algebraic charts. -/
theorem exists_projectiveLine_reciprocalFunction :
    ∃ g : P.functionField, g ≠ 0 ∧
      openFunctionFieldMap (chartMap ℂ false) g = a ∧
      openFunctionFieldMap (chartMap ℂ true) g⁻¹ = a := by
  let e := openFunctionFieldIso (chartMap ℂ false)
  let g := e.inv a
  have ha : a ≠ 0 := by
    have h := open_pullback_coordinate_mul
    intro hz
    rw [hz, map_zero, zero_mul] at h
    exact zero_ne_one h
  have hZero : openFunctionFieldMap (chartMap ℂ false) g = a :=
    ConcreteCategory.congr_hom e.inv_hom_id a
  have hNe : g ≠ 0 := by
    intro h
    apply ha
    simpa only [h, map_zero] using hZero.symm
  refine ⟨g, hNe, hZero, ?_⟩
  have h := genericFieldMap_congr (reciprocalChart_compatibility ℂ)
    (genericPoint_eq_of_isOpenImmersion (zeroChartOverlap ℂ ≫ chartMap ℂ false))
    (genericPoint_eq_of_isOpenImmersion (infinityChartOverlap ℂ ≫ chartMap ℂ true))
  change openFunctionFieldMap (zeroChartOverlap ℂ ≫ chartMap ℂ false) =
    openFunctionFieldMap (infinityChartOverlap ℂ ≫ chartMap ℂ true) at h
  rw [openFunctionFieldMap_comp', openFunctionFieldMap_comp'] at h
  have h' : openFunctionFieldMap (infinityChartOverlap ℂ) (openFunctionFieldMap (chartMap ℂ true) g) =
      openFunctionFieldMap (zeroChartOverlap ℂ) a := by
    have hAt := ConcreteCategory.congr_hom h.symm g
    simpa only [ConcreteCategory.comp_apply, hZero] using hAt
  let m := (openFunctionFieldMap (infinityChartOverlap ℂ)).hom
  apply m.injective
  change m ((openFunctionFieldMap (chartMap ℂ true)).hom g⁻¹) = m a
  rw [map_inv₀, map_inv₀]
  change (openFunctionFieldMap (infinityChartOverlap ℂ)
    (openFunctionFieldMap (chartMap ℂ true) g))⁻¹ = openFunctionFieldMap (infinityChartOverlap ℂ) a
  rw [h']
  have hn : openFunctionFieldMap (zeroChartOverlap ℂ) a ≠ 0 :=
    (map_ne_zero_iff _ (openFunctionFieldMap (zeroChartOverlap ℂ)).hom.injective).mpr ha
  apply mul_left_cancel₀ hn
  rw [mul_inv_cancel₀ hn, open_pullback_coordinate_mul]

#print axioms exists_projectiveLine_reciprocalFunction

end
end Mumford.Betti
