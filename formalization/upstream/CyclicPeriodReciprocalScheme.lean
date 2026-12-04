import Mumford.CyclicPeriodReciprocalNormalization
import MumfordUpstream.CyclicPeriodCompactDeck
import OAI.NumberTheory.PiExponent.Geometry.CurveModelInfinityGenericPoint
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! The reciprocal Kummer equation gives an étale chart of the actual compact normalization. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open OAI.PiExponent.CurveNormalizationModel OAI.PiExponent.CurveZeroPole

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable (b : CoverType) (p : IncidenceIndex → ℂ)

section Reciprocal

variable [Fact (Irreducible (coverPolynomial b p))]

private abbrev invParameter := (parameter b p)⁻¹
private abbrev hInvParameter := transcendental_inverse (parameter b p) (parameter_transcendental b p)
private abbrev reciprocalChart := parameterChart (invParameter b p) (hInvParameter b p)

local instance reciprocalLineAlgebra : Algebra ℂ[X] (CurveField b p) :=
  parameterPolynomialAlgebra (invParameter b p) (hInvParameter b p)

local instance reciprocalLineScalar : SMul ℂ[X] (CurveField b p) :=
  (reciprocalLineAlgebra b p).toSMul

local instance reciprocalLocalizedAlgebra : Algebra (ReciprocalBaseRing b p) (CurveField b p) :=
  reciprocalOpenFieldAlgebra b p

local instance reciprocalLocalizedScalar : SMul (ReciprocalBaseRing b p) (CurveField b p) :=
  (reciprocalLocalizedAlgebra b p).toSMul

local instance reciprocalBaseScalar : SMul ℂ[X] (ReciprocalBaseRing b p) :=
  (show Algebra ℂ[X] (ReciprocalBaseRing b p) from inferInstance).toSMul

private theorem reciprocalParameterMap :
    (algebraMap (ReciprocalBaseRing b p) (CurveField b p)).comp
      (algebraMap ℂ[X] (ReciprocalBaseRing b p)) =
        algebraMap ℂ[X] (CurveField b p) := by
  apply Polynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply, reciprocalOpenFieldAlgebra_map,
      ← IsScalarTower.algebraMap_apply ℂ[X] (ReciprocalBaseRing b p) (RatFunc ℂ),
      RatFunc.algebraMap_C, parameterPolynomialAlgebra_map, Polynomial.aeval_C]
    change algebraMap (RatFunc ℂ) (CurveField b p)
      (reciprocalRatFunc (algebraMap ℂ (RatFunc ℂ) c)) = _
    rw [AlgEquiv.commutes]
    exact (IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) (CurveField b p) c).symm
  · rw [RingHom.comp_apply, reciprocalOpenFieldAlgebra_map,
      ← IsScalarTower.algebraMap_apply ℂ[X] (ReciprocalBaseRing b p) (RatFunc ℂ),
      RatFunc.algebraMap_X, reciprocalRatFunc_X, map_inv₀,
      parameterPolynomialAlgebra_map, Polynomial.aeval_X]
    rfl

private theorem reciprocalChartTower :
    IsScalarTower ℂ[X] (ReciprocalBaseRing b p) (CurveField b p) := by
  exact IsScalarTower.of_algebraMap_eq' (reciprocalParameterMap b p).symm

private theorem reciprocalField_isLocalizationAway :
    IsLocalization.Away (algebraMap ℂ[X] (CurveField b p) (coverReciprocalPolynomial b p))
      (CurveField b p) := by
  have h : algebraMap ℂ[X] (CurveField b p) (coverReciprocalPolynomial b p) ≠ 0 := by
    rw [← RingHom.congr_fun (reciprocalParameterMap b p) (coverReciprocalPolynomial b p),
      RingHom.comp_apply, reciprocalOpenFieldAlgebra_map,
      ← IsScalarTower.algebraMap_apply ℂ[X] (ReciprocalBaseRing b p) (RatFunc ℂ)]
    simpa only [map_zero] using (algebraMap (RatFunc ℂ) (CurveField b p)).injective.ne (reciprocalRatFunc.injective.ne
      ((IsFractionRing.injective ℂ[X] (RatFunc ℂ)).ne (coverReciprocalPolynomial_ne_zero b p)))
  apply IsLocalization.of_le_isUnit
  rintro x ⟨j, rfl⟩
  exact h.isUnit.pow j

private def reciprocalLocalizationMap :
    reciprocalChart b p →+*
      (letI := reciprocalOpenFieldAlgebra b p; integralClosure (ReciprocalBaseRing b p) (CurveField b p)) := by
  exact @integralClosureTowerHom ℂ[X] (ReciprocalBaseRing b p) (CurveField b p)
    _ _ _ _ (reciprocalLineAlgebra b p) (reciprocalLocalizedAlgebra b p) (reciprocalChartTower b p)

private def toReciprocalChart :
    Spec (.of (ReciprocalOpenRing b p)) ⟶ Spec (.of (reciprocalChart b p)) :=
  Spec.map (CommRingCat.ofHom ((reciprocalOpenIntegralClosureEquiv b p).symm.toRingHom.comp
    (reciprocalLocalizationMap b p)))

private theorem toReciprocalChart_isOpenImmersion :
    IsOpenImmersion (toReciprocalChart b p) := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (reciprocalLocalizationMap b p))) :=
    @integralClosureTower_SpecMap_isOpenImmersion ℂ[X] (ReciprocalBaseRing b p) (CurveField b p)
      _ _ _ _ (reciprocalLineAlgebra b p) (reciprocalLocalizedAlgebra b p) (reciprocalChartTower b p)
      (coverReciprocalPolynomial b p) _ (reciprocalField_isLocalizationAway b p)
  let e := (reciprocalOpenIntegralClosureEquiv b p).symm
  have : IsIso (CommRingCat.ofHom e.toRingHom) :=
    inferInstanceAs (IsIso e.toCommRingCatIso.hom)
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom (e.toRingHom.comp
    (reciprocalLocalizationMap b p))))
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  infer_instance

/-- The explicit reciprocal affine ring maps into the original function field. -/
def reciprocalOpenGenericFieldMap : ReciprocalOpenRing b p →+* CurveField b p :=
  (integralClosure (ReciprocalBaseRing b p) (CurveField b p)).val.toRingHom.comp
    (reciprocalOpenIntegralClosureEquiv b p).toRingHom

private theorem toReciprocalChart_generic_ring :
    (reciprocalOpenGenericFieldMap b p).comp
      ((reciprocalOpenIntegralClosureEquiv b p).symm.toRingHom.comp (reciprocalLocalizationMap b p)) =
        algebraMap (reciprocalChart b p) (CurveField b p) := by
  apply RingHom.ext
  intro a
  change ((reciprocalOpenIntegralClosureEquiv b p)
    ((reciprocalOpenIntegralClosureEquiv b p).symm (reciprocalLocalizationMap b p a)) : CurveField b p) =
      (a : CurveField b p)
  rw [AlgEquiv.apply_symm_apply]
  rfl

private theorem reciprocalLocalizationMap_commutes (q : ℂ[X]) :
    reciprocalLocalizationMap b p (algebraMap ℂ[X] (reciprocalChart b p) q) =
      algebraMap (ReciprocalBaseRing b p) (integralClosure (ReciprocalBaseRing b p) (CurveField b p))
        (algebraMap ℂ[X] (ReciprocalBaseRing b p) q) := by
  apply Subtype.ext
  change algebraMap ℂ[X] (CurveField b p) q =
    algebraMap (ReciprocalBaseRing b p) (CurveField b p) (algebraMap ℂ[X] (ReciprocalBaseRing b p) q)
  exact (RingHom.congr_fun (reciprocalParameterMap b p) q).symm

private theorem toReciprocalChart_over_projection :
    toReciprocalChart b p ≫ parameterChartProjection (invParameter b p) (hInvParameter b p) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ[X] (ReciprocalOpenRing b p))) := by
  unfold toReciprocalChart parameterChartProjection
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun f : ℂ[X] →+* ReciprocalOpenRing b p => Spec.map (CommRingCat.ofHom f))
  apply RingHom.ext
  intro q
  change (reciprocalOpenIntegralClosureEquiv b p).symm
    (reciprocalLocalizationMap b p (algebraMap ℂ[X] (reciprocalChart b p) q)) =
      algebraMap ℂ[X] (ReciprocalOpenRing b p) q
  rw [reciprocalLocalizationMap_commutes, IsScalarTower.algebraMap_apply ℂ[X] (ReciprocalBaseRing b p)
    (ReciprocalOpenRing b p)]
  exact (reciprocalOpenIntegralClosureEquiv b p).symm.commutes _

private theorem toReciprocalChart_range :
    Set.range (toReciprocalChart b p) =
      (PrimeSpectrum.basicOpen
        (algebraMap ℂ[X] (reciprocalChart b p) (coverReciprocalPolynomial b p)) :
          Set (PrimeSpectrum (reciprocalChart b p))) := by
  let T := integralClosure (ReciprocalBaseRing b p) (CurveField b p)
  let : Algebra (reciprocalChart b p) T := (reciprocalLocalizationMap b p).toAlgebra
  have : IsLocalization.Away
      (algebraMap ℂ[X] (reciprocalChart b p) (coverReciprocalPolynomial b p)) T :=
    @integralClosureTower_isLocalizationAway ℂ[X] (ReciprocalBaseRing b p) (CurveField b p)
      _ _ _ _ (reciprocalLineAlgebra b p) (reciprocalLocalizedAlgebra b p) (reciprocalChartTower b p)
      (coverReciprocalPolynomial b p) _ (reciprocalField_isLocalizationAway b p)
  have hRange : Set.range (Spec.map (CommRingCat.ofHom (reciprocalLocalizationMap b p))) = _ :=
    PrimeSpectrum.localization_away_comap_range T (algebraMap ℂ[X] (reciprocalChart b p)
      (coverReciprocalPolynomial b p))
  let e := (reciprocalOpenIntegralClosureEquiv b p).symm
  have : IsIso (CommRingCat.ofHom e.toRingHom) :=
    inferInstanceAs (IsIso e.toCommRingCatIso.hom)
  have hsurj : Function.Surjective (Spec.map (CommRingCat.ofHom e.toRingHom)) :=
    (Spec.map (CommRingCat.ofHom e.toRingHom)).homeomorph.surjective
  rw [← hRange]
  change Set.range (Spec.map (CommRingCat.ofHom (e.toRingHom.comp (reciprocalLocalizationMap b p)))) = _
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨Spec.map (CommRingCat.ofHom e.toRingHom) q, rfl⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨r, rfl⟩ := hsurj q
    exact ⟨r, rfl⟩

end Reciprocal

/-- The explicit reciprocal equation is an actual open of the proper curve. -/
def compactPeriodReciprocalOpen (hp : Function.Injective p) :
    Spec (.of (ReciprocalOpenRing b p)) ⟶ compactPeriodCurve b p hp := by
  letI : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  exact toReciprocalChart b p ≫ infinityChartInclusion (parameter b p) (parameter_transcendental b p)

theorem compactPeriodReciprocalOpen_isOpenImmersion (hp : Function.Injective p) :
    IsOpenImmersion (compactPeriodReciprocalOpen b p hp) := by
  let : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  have := toReciprocalChart_isOpenImmersion b p
  change IsOpenImmersion (toReciprocalChart b p ≫
    infinityChartInclusion (parameter b p) (parameter_transcendental b p))
  infer_instance

/-- The generic point of the reciprocal ring is the same generic point
as the one of the actual compact normalization. -/
theorem compactPeriodReciprocalOpen_generic (hp : Function.Injective p) :
    letI : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
    Spec.map (CommRingCat.ofHom (reciprocalOpenGenericFieldMap b p)) ≫ compactPeriodReciprocalOpen b p hp =
      compactPeriodGenericPoint b p hp := by
  let : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  let : FiniteDimensional (IntermediateField.adjoin ℂ {parameter b p}) (CurveField b p) :=
    FiniteDimensional.of_finrank_pos (by
      rw [normalizedCurve_rank b p hp]
      exact Nat.pos_of_ne_zero b.coverDegree_ne_zero)
  change Spec.map (CommRingCat.ofHom (reciprocalOpenGenericFieldMap b p)) ≫
    (toReciprocalChart b p ≫ infinityChartInclusion (parameter b p) (parameter_transcendental b p)) =
      parameterCurveGenericPoint (parameter b p) (parameter_transcendental b p)
  rw [parameterCurveGenericPoint_eq_infinityChart, ← Category.assoc, toReciprocalChart,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, toReciprocalChart_generic_ring]

theorem compactPeriodReciprocalOpen_over_projection (hp : Function.Injective p) :
    compactPeriodReciprocalOpen b p hp ≫ compactPeriodProjection b p hp =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ[X] (ReciprocalOpenRing b p))) ≫
        OAI.PiExponent.ProjectiveLine.chartMap ℂ true := by
  let : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  change (toReciprocalChart b p ≫ infinityChartInclusion (parameter b p)
    (parameter_transcendental b p)) ≫ parameterCurveProjection (parameter b p)
      (parameter_transcendental b p) = _
  rw [Category.assoc, infinityChart_projection, ← Category.assoc, toReciprocalChart_over_projection]

theorem compactPeriodReciprocalOpen_over_base (hp : Function.Injective p) :
    compactPeriodReciprocalOpen b p hp ≫ compactPeriodStructureMap b p hp =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (ReciprocalOpenRing b p))) := by
  unfold compactPeriodStructureMap
  rw [← Category.assoc, compactPeriodReciprocalOpen_over_projection, Category.assoc,
    OAI.PiExponent.ProjectiveLine.chartMap_structureMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun f : ℂ →+* ReciprocalOpenRing b p => Spec.map (CommRingCat.ofHom f))
  exact (IsScalarTower.algebraMap_eq ℂ ℂ[X] (ReciprocalOpenRing b p)).symm

/-- The reciprocal affine open is exactly the inverse image of the basic
open of the reversed branch polynomial. It includes the entire fibre at infinity. -/
theorem compactPeriodReciprocalOpen_range (hp : Function.Injective p) :
    Set.range (compactPeriodReciprocalOpen b p hp) =
      (compactPeriodProjection b p hp) ⁻¹'
        ((OAI.PiExponent.ProjectiveLine.chartMap ℂ true) ''
          (PrimeSpectrum.basicOpen (coverReciprocalPolynomial b p) : Set (PrimeSpectrum ℂ[X]))) := by
  let : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  let f := parameter b p
  let hf := parameter_transcendental b p
  let j := toReciprocalChart b p
  let i := infinityChartInclusion f hf
  let π := parameterCurveProjection f hf
  let π₀ := parameterChartProjection (invParameter b p) (hInvParameter b p)
  let a := OAI.PiExponent.ProjectiveLine.chartMap ℂ true
  change Set.range (j ≫ i) = π ⁻¹'
    (a '' (PrimeSpectrum.basicOpen (coverReciprocalPolynomial b p) : Set (PrimeSpectrum ℂ[X])))
  have hπ (y : Spec (.of (reciprocalChart b p))) :
      π (i y) = a (π₀ y) :=
    congrArg (fun g : Spec (.of (reciprocalChart b p)) ⟶ OAI.PiExponent.ProjectiveLine.projectiveLine ℂ => g y)
      (infinityChart_projection f hf)
  have hmem (y : Spec (.of (reciprocalChart b p))) :
      π₀ y ∈ (PrimeSpectrum.basicOpen (coverReciprocalPolynomial b p) : Set (PrimeSpectrum ℂ[X])) ↔
        y ∈ Set.range j := by
    rw [toReciprocalChart_range b p]
    rfl
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨π₀ (j q), (hmem (j q)).mpr ⟨q, rfl⟩, (hπ (j q)).symm⟩
  · rintro ⟨t, ht, hx⟩
    have hx' : x ∈ (π ⁻¹ᵁ a.opensRange) := ⟨t, hx⟩
    rw [parameterCurveProjection_preimage_infinity f hf] at hx'
    obtain ⟨y, rfl⟩ := hx'
    have ht' : π₀ y = t := a.isOpenEmbedding.isEmbedding.injective ((hπ y).symm.trans hx.symm)
    have hy : y ∈ Set.range j := (hmem y).mp (ht' ▸ ht)
    obtain ⟨q, rfl⟩ := hy
    exact ⟨q, rfl⟩

#print axioms compactPeriodReciprocalOpen_isOpenImmersion
#print axioms compactPeriodReciprocalOpen_range
#print axioms compactPeriodReciprocalOpen_generic
#print axioms compactPeriodReciprocalOpen_over_projection
#print axioms compactPeriodReciprocalOpen_over_base

end

end MumfordUpstream.CyclicPeriodCompactCurve
