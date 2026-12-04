import Mumford.CyclicPeriodUnbranchedNormalization
import MumfordUpstream.CyclicPeriodCompactDeck
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! The explicit Kummer algebra is an open chart of the actual normalized curve. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open OAI.PiExponent.CurveNormalizationModel
open OAI.PiExponent.CurveZeroPole
open OAI.PiExponent

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option linter.style.haveILetI false

variable (b : CoverType) (p : IncidenceIndex → ℂ)

section FunctionField

variable [Fact (Irreducible (coverPolynomial b p))]

/-- The parameter algebra of the compact normalization is the standard
polynomial embedding through the rational function field. -/
theorem parameterPolynomialMap :
    letI := parameterPolynomialAlgebra (parameter b p) (parameter_transcendental b p)
    (algebraMap (RatFunc ℂ) (CurveField b p)).comp (algebraMap ℂ[X] (RatFunc ℂ)) =
      algebraMap ℂ[X] (CurveField b p) := by
  letI := parameterPolynomialAlgebra (parameter b p) (parameter_transcendental b p)
  apply Polynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply, RatFunc.algebraMap_C, parameterPolynomialAlgebra_map, Polynomial.aeval_C]
    exact (IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) (CurveField b p) c).symm
  · rw [RingHom.comp_apply, RatFunc.algebraMap_X, parameterPolynomialAlgebra_map, Polynomial.aeval_X]
    rfl

private theorem periodChartTower :
    letI := parameterPolynomialAlgebra (parameter b p) (parameter_transcendental b p)
    @IsScalarTower ℂ[X] (UnbranchedBaseRing b p) (CurveField b p)
      Algebra.toSMul Algebra.toSMul Algebra.toSMul := by
  letI := parameterPolynomialAlgebra (parameter b p) (parameter_transcendental b p)
  apply IsScalarTower.of_algebraMap_eq
  intro q
  rw [← RingHom.congr_fun (parameterPolynomialMap b p) q, RingHom.comp_apply,
    IsScalarTower.algebraMap_apply ℂ[X] (UnbranchedBaseRing b p) (RatFunc ℂ),
    ← IsScalarTower.algebraMap_apply (UnbranchedBaseRing b p) (RatFunc ℂ) (CurveField b p)]

private theorem periodField_isLocalizationAway :
    letI := parameterPolynomialAlgebra (parameter b p) (parameter_transcendental b p)
    IsLocalization.Away
      (algebraMap ℂ[X] (CurveField b p) (coverBranchPolynomial b p)) (CurveField b p) := by
  letI := parameterPolynomialAlgebra (parameter b p) (parameter_transcendental b p)
  have h : algebraMap ℂ[X] (CurveField b p) (coverBranchPolynomial b p) ≠ 0 := by
    rw [← RingHom.congr_fun (parameterPolynomialMap b p) (coverBranchPolynomial b p), RingHom.comp_apply]
    exact (map_ne_zero_iff _ (algebraMap (RatFunc ℂ) (CurveField b p)).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective ℂ[X] (RatFunc ℂ))).mpr
        (coverBranchPolynomial_ne_zero b p))
  apply IsLocalization.of_le_isUnit
  rintro x ⟨j, rfl⟩
  exact h.isUnit.pow j

private abbrev PeriodChart := parameterChart (parameter b p) (parameter_transcendental b p)

private def chartLocalizationMap :
    PeriodChart b p →+* integralClosure (UnbranchedBaseRing b p) (CurveField b p) := by
  letI := parameterPolynomialAlgebra (parameter b p) (parameter_transcendental b p)
  exact @integralClosureTowerHom ℂ[X] (UnbranchedBaseRing b p) (CurveField b p)
    _ _ _ _ _ _ (periodChartTower b p)

private def unbranchedToZeroChart :
    Spec (.of (UnbranchedCoverRing b p)) ⟶ Spec (.of (PeriodChart b p)) :=
  Spec.map (CommRingCat.ofHom ((unbranchedIntegralClosureEquiv b p).symm.toRingHom.comp
    (chartLocalizationMap b p)))

private theorem unbranchedToZeroChart_isOpenImmersion :
    IsOpenImmersion (unbranchedToZeroChart b p) := by
  letI := parameterPolynomialAlgebra (parameter b p) (parameter_transcendental b p)
  letI := periodChartTower b p
  letI := periodField_isLocalizationAway b p
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (chartLocalizationMap b p))) :=
    integralClosureTower_SpecMap_isOpenImmersion (S := UnbranchedBaseRing b p)
      (E := CurveField b p) (coverBranchPolynomial b p)
  let e := (unbranchedIntegralClosureEquiv b p).symm
  have : IsIso (CommRingCat.ofHom e.toRingHom) :=
    inferInstanceAs (IsIso e.toCommRingCatIso.hom)
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom (e.toRingHom.comp
    (chartLocalizationMap b p))))
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom e.toRingHom)) := by infer_instance
  infer_instance

private theorem range_unbranchedToZeroChart :
    Set.range (unbranchedToZeroChart b p) =
      (PrimeSpectrum.basicOpen
        (algebraMap ℂ[X] (PeriodChart b p) (coverBranchPolynomial b p)) :
          Set (PrimeSpectrum (PeriodChart b p))) := by
  letI := parameterPolynomialAlgebra (parameter b p) (parameter_transcendental b p)
  letI := periodChartTower b p
  letI := periodField_isLocalizationAway b p
  let T := integralClosure (UnbranchedBaseRing b p) (CurveField b p)
  letI : Algebra (PeriodChart b p) T := (chartLocalizationMap b p).toAlgebra
  haveI : IsLocalization.Away
      (algebraMap ℂ[X] (PeriodChart b p) (coverBranchPolynomial b p)) T :=
    integralClosureTower_isLocalizationAway (coverBranchPolynomial b p)
  have hRange : Set.range (Spec.map (CommRingCat.ofHom (chartLocalizationMap b p))) = _ :=
    PrimeSpectrum.localization_away_comap_range T (algebraMap ℂ[X] (PeriodChart b p)
      (coverBranchPolynomial b p))
  let e := (unbranchedIntegralClosureEquiv b p).symm
  haveI : IsIso (CommRingCat.ofHom e.toRingHom) :=
    inferInstanceAs (IsIso e.toCommRingCatIso.hom)
  have hsurj : Function.Surjective (Spec.map (CommRingCat.ofHom e.toRingHom)) :=
    (Spec.map (CommRingCat.ofHom e.toRingHom)).homeomorph.surjective
  rw [← hRange]
  change Set.range (Spec.map (CommRingCat.ofHom (e.toRingHom.comp (chartLocalizationMap b p)))) = _
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨Spec.map (CommRingCat.ofHom e.toRingHom) q, rfl⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨r, rfl⟩ := hsurj q
    exact ⟨r, rfl⟩

private theorem unbranchedToZeroChart_generic_ring :
    (unbranchedToPeriodField b p).toRingHom.comp
      ((unbranchedIntegralClosureEquiv b p).symm.toRingHom.comp (chartLocalizationMap b p)) =
        algebraMap (PeriodChart b p) (CurveField b p) := by
  apply RingHom.ext
  intro x
  change unbranchedToPeriodField b p
    ((unbranchedIntegralClosureEquiv b p).symm (chartLocalizationMap b p x)) =
      (x : CurveField b p)
  rw [← unbranchedIntegralClosureEquiv_apply_val, AlgEquiv.apply_symm_apply]
  rfl

end FunctionField

/-- The actual finite étale Kummer algebra embeds as an affine open in the
proper algebraic normalization. -/
def compactPeriodUnbranchedOpen (hp : Function.Injective p) :
    Spec (.of (UnbranchedCoverRing b p)) ⟶ compactPeriodCurve b p hp := by
  letI : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  exact unbranchedToZeroChart b p ≫
    zeroChartInclusion (parameter b p) (parameter_transcendental b p)

theorem compactPeriodUnbranchedOpen_isOpenImmersion (hp : Function.Injective p) :
    IsOpenImmersion (compactPeriodUnbranchedOpen b p hp) := by
  letI : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  have := unbranchedToZeroChart_isOpenImmersion b p
  change IsOpenImmersion (unbranchedToZeroChart b p ≫
    zeroChartInclusion (parameter b p) (parameter_transcendental b p))
  infer_instance

/-- The open chart uses the same identification with the original function
field as the generic point of the compact normalization. -/
theorem unbranchedGeneric_comp_open (hp : Function.Injective p) :
    Spec.map (CommRingCat.ofHom (unbranchedToPeriodField b p).toRingHom) ≫
      compactPeriodUnbranchedOpen b p hp = compactPeriodGenericPoint b p hp := by
  letI : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  letI : FiniteDimensional (IntermediateField.adjoin ℂ {parameter b p}) (CurveField b p) :=
    FiniteDimensional.of_finrank_pos (by
      rw [normalizedCurve_rank b p hp]
      exact Nat.pos_of_ne_zero b.coverDegree_ne_zero)
  change Spec.map (CommRingCat.ofHom (unbranchedToPeriodField b p).toRingHom) ≫
    (unbranchedToZeroChart b p ≫ zeroChartInclusion (parameter b p) (parameter_transcendental b p)) =
      parameterCurveGenericPoint (parameter b p) (parameter_transcendental b p)
  rw [parameterCurveGenericPoint_eq_zeroChart, ← Category.assoc, unbranchedToZeroChart,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, unbranchedToZeroChart_generic_ring]

theorem compactPeriodUnbranchedOpen_over_projection (hp : Function.Injective p) :
    compactPeriodUnbranchedOpen b p hp ≫ compactPeriodProjection b p hp =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ[X] (UnbranchedCoverRing b p))) ≫
        ProjectiveLine.chartMap ℂ false := by
  letI : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  letI := parameterPolynomialAlgebra (parameter b p) (parameter_transcendental b p)
  letI := periodChartTower b p
  change (unbranchedToZeroChart b p ≫ zeroChartInclusion (parameter b p)
    (parameter_transcendental b p)) ≫ parameterCurveProjection (parameter b p)
      (parameter_transcendental b p) = _
  rw [Category.assoc, zeroChart_projection, ← Category.assoc]
  congr 1
  unfold unbranchedToZeroChart parameterChartProjection
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun f : ℂ[X] →+* UnbranchedCoverRing b p => Spec.map (CommRingCat.ofHom f))
  apply RingHom.ext
  intro q
  apply unbranchedToPeriodField_injective b p
  have h := RingHom.congr_fun (unbranchedToZeroChart_generic_ring b p)
    (algebraMap ℂ[X] (PeriodChart b p) q)
  change unbranchedToPeriodField b p
    ((unbranchedIntegralClosureEquiv b p).symm (chartLocalizationMap b p
      (algebraMap ℂ[X] (PeriodChart b p) q))) =
     algebraMap (PeriodChart b p) (CurveField b p) (algebraMap ℂ[X] (PeriodChart b p) q) at h
  change unbranchedToPeriodField b p
    ((unbranchedIntegralClosureEquiv b p).symm (chartLocalizationMap b p
      (algebraMap ℂ[X] (PeriodChart b p) q))) =
    unbranchedToPeriodField b p (algebraMap ℂ[X] (UnbranchedCoverRing b p) q)
  rw [← IsScalarTower.algebraMap_apply ℂ[X] (PeriodChart b p) (CurveField b p) q] at h
  rw [h, IsScalarTower.algebraMap_apply ℂ[X] (UnbranchedBaseRing b p) (CurveField b p),
    IsScalarTower.algebraMap_apply ℂ[X] (UnbranchedBaseRing b p) (UnbranchedCoverRing b p),
    AlgHom.commutes]

/-- The open embedding also respects the complex structure maps. -/
theorem compactPeriodUnbranchedOpen_over_base (hp : Function.Injective p) :
    compactPeriodUnbranchedOpen b p hp ≫ compactPeriodStructureMap b p hp =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (UnbranchedCoverRing b p))) := by
  unfold compactPeriodStructureMap
  rw [← Category.assoc, compactPeriodUnbranchedOpen_over_projection, Category.assoc,
    ProjectiveLine.chartMap_structureMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun f : ℂ →+* UnbranchedCoverRing b p => Spec.map (CommRingCat.ofHom f))
  exact (IsScalarTower.algebraMap_eq ℂ ℂ[X] (UnbranchedCoverRing b p)).symm

/-- The chart is precisely the inverse image of the complement of the
eight marked points in the finite parameter chart. -/
theorem compactPeriodUnbranchedOpen_range (hp : Function.Injective p) :
    Set.range (compactPeriodUnbranchedOpen b p hp) =
      (compactPeriodProjection b p hp) ⁻¹'
        ((ProjectiveLine.chartMap ℂ false) ''
          (PrimeSpectrum.basicOpen (coverBranchPolynomial b p) : Set (PrimeSpectrum ℂ[X]))) := by
  letI : Fact (Irreducible (coverPolynomial b p)) := ⟨coverPolynomial_irreducible b p hp⟩
  let f := parameter b p
  let hf := parameter_transcendental b p
  let j := unbranchedToZeroChart b p
  let i := zeroChartInclusion f hf
  let π := parameterCurveProjection f hf
  let π₀ := parameterChartProjection f hf
  let a := ProjectiveLine.chartMap ℂ false
  change Set.range (j ≫ i) = π ⁻¹'
    (a '' (PrimeSpectrum.basicOpen (coverBranchPolynomial b p) : Set (PrimeSpectrum ℂ[X])))
  have hπ (y : Spec (.of (PeriodChart b p))) : π (i y) = a (π₀ y) :=
    congrArg (fun g : Spec (.of (PeriodChart b p)) ⟶ ProjectiveLine.projectiveLine ℂ => g y)
      (zeroChart_projection f hf)
  have hmem (y : Spec (.of (PeriodChart b p))) :
      π₀ y ∈ (PrimeSpectrum.basicOpen (coverBranchPolynomial b p) : Set (PrimeSpectrum ℂ[X])) ↔
        y ∈ Set.range j := by
    rw [range_unbranchedToZeroChart b p]
    rfl
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨π₀ (j q), (hmem (j q)).mpr ⟨q, rfl⟩, (hπ (j q)).symm⟩
  · rintro ⟨t, ht, hx⟩
    have hx' : x ∈ (π ⁻¹ᵁ a.opensRange) := ⟨t, hx⟩
    rw [parameterCurveProjection_preimage_zero f hf] at hx'
    obtain ⟨y, rfl⟩ := hx'
    have ht' : π₀ y = t := a.isOpenEmbedding.isEmbedding.injective ((hπ y).symm.trans hx.symm)
    have hy : y ∈ Set.range j := (hmem y).mp (ht' ▸ ht)
    obtain ⟨q, rfl⟩ := hy
    exact ⟨q, rfl⟩

#print axioms compactPeriodUnbranchedOpen_isOpenImmersion
#print axioms unbranchedGeneric_comp_open
#print axioms compactPeriodUnbranchedOpen_over_projection
#print axioms compactPeriodUnbranchedOpen_over_base
#print axioms compactPeriodUnbranchedOpen_range

end

end MumfordUpstream.CyclicPeriodCompactCurve
