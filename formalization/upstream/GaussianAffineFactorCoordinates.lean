import MumfordUpstream.GaussianWeierstrassAffineOrbits
import MumfordUpstream.GaussianParameterUnitBoundary
import MumfordUpstream.CyclicPeriodCompactPointRotation
import MumfordUpstream.CyclicPeriodPositiveBranchRotation
import MumfordUpstream.GaussianOrderedRotations
import MumfordUpstream.GaussianEllipticMatchingRotation

/-! Coordinates of the five points cut out by an affine character of
the ordered Gaussian product. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open CategoryTheory
open Mumford.Cubic
open Mumford.CyclicPeriodField
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.GaussianWeierstrassScheme
open MumfordUpstream.GaussianWeierstrassPointQuotient
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable (p : IncidenceIndex → ℂ) (χ : affineComplexPoints (OrderedAffineRing p))

theorem orderedAffineCharacter_compactCyclicPoint (hp : Function.Injective p) (i : Fin 3) :
    affineSchemePointEquiv _ (χ.comp (orderedCurveAffineInclusion p i)) ≫
      compactPeriodUnbranchedOpenOver .gaussian p hp =
        compactPeriodPathInclusion .gaussian p hp ((orderedPointOfCharacter p χ).1 i) := by
  rw [compactPeriodPathInclusion_eq_pointMap]
  change _ = (unbranchedCoverSchemeHomeomorph .gaussian p).symm
    (unbranchedCoverAffineHomeomorph .gaussian p (χ.comp (orderedCurveAffineInclusion p i))) ≫
      compactPeriodUnbranchedOpenOver .gaussian p hp
  simp [unbranchedCoverSchemeHomeomorph]
  rfl

theorem orderedAffineCharacter_compactOrdinaryEllipticPoint :
    ∃ z : FinitePoint .E₀, z.val = (orderedPointOfCharacter p χ).2.1.val ∧
      affineSchemePointEquiv _ (χ.comp (ellipticAffineInclusion p)) ≫ auxiliaryUnmarkedChartOver .E₀ =
        finitePointInclusion .E₀ z := by
  let η := (χ.comp (ellipticAffineInclusion p)).comp (Algebra.algHom ℂ (AffineRing .E₀) (AuxiliaryOpenRing .E₀))
  refine ⟨affinePointHomeomorph .E₀ η,rfl,?_⟩
  exact auxiliaryUnmarkedChartOver_character .E₀ (χ.comp (ellipticAffineInclusion p))

theorem orderedAffineCharacter_compactQuarticPoint :
    ∃ z : FiniteUnmarkedPoint .E_g,
      (finiteGaussianOriginalCoordinates z).val = (orderedPointOfCharacter p χ).2.2.val ∧
      affineSchemePointEquiv _ (χ.comp (gaussianAffineInclusion p)) ≫ auxiliaryUnmarkedChartOver .E_g =
        finitePointInclusion .E_g z.val := by
  let η := (χ.comp (gaussianAffineInclusion p)).comp (Algebra.algHom ℂ (AffineRing .E_g) (AuxiliaryOpenRing .E_g))
  let w := affinePointHomeomorph .E_g η
  let a := (orderedPointOfCharacter p χ).2.2
  have h : finiteParameterPoint w.val.1 ∉ markedParameters .E_g := by
    change finiteParameterPoint a.val.1 ∉
      {finiteParameterPoint 0, finiteParameterPoint 1, reciprocalParameterPoint 0}
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h => a.property.1 (nativeFiniteParameterPoint_injective h),
      fun h => a.property.2.1 (nativeFiniteParameterPoint_injective h),
      nativeFiniteParameterPoint_ne_infinity _⟩
  refine ⟨⟨w,h⟩,?_,auxiliaryUnmarkedChartOver_character .E_g (χ.comp (gaussianAffineInclusion p))⟩
  have h0 : χ (normalizedRoot p) ≠ 0 := by
    have hu := ((normalizedRootUnit p).isUnit.map χ).ne_zero
    exact (normalizedRootUnit_val p) ▸ hu
  have hrel := congrArg (fun u : (OrderedAffineRing p)ˣ => χ ↑u) (sourceOriginalRoot_mul_normalized p)
  simp only [Units.val_mul, normalizedRootUnit_val, sourceSProductUnit_val, map_mul, map_sub, map_one] at hrel
  change (χ (sourceS p), χ (sourceS p)*(χ (sourceS p)-1)/χ (normalizedRoot p)) =
    (χ (sourceS p), χ ↑(sourceOriginalRoot p))
  exact Prod.ext rfl ((eq_div_iff h0).mpr hrel).symm

theorem orderedAffineCharacter_cyclic_matchingRotation (hp : Function.Injective p)
    (χ' : affineComplexPoints (OrderedAffineRing p)) (g : OrderedRotations)
    (hχ : orderedPointOfCharacter p χ' = rotatedPoint (orderedPointOfCharacter p χ) g.1 g.2)
    (i : Fin 3) :
    let z := positivePrimitiveDeckRoot .gaussian ^ (g.2 i.castSucc).val
    let hz : z ^ CoverType.gaussian.coverDegree = 1 := by
      rw [pow_right_comm, (positivePrimitiveDeckRoot_isPrimitive .gaussian).pow_eq_one, one_pow]
    affineSchemePointEquiv _ (χ.comp (orderedCurveAffineInclusion p (g.1 i))) ≫
      compactPeriodUnbranchedOpenOver .gaussian p hp ≫ (compactPeriodDeckOver .gaussian p hp z hz).hom =
    affineSchemePointEquiv _ (χ'.comp (orderedCurveAffineInclusion p i)) ≫
      compactPeriodUnbranchedOpenOver .gaussian p hp := by
  intro z hz
  rw [← Category.assoc, orderedAffineCharacter_compactCyclicPoint, orderedAffineCharacter_compactCyclicPoint]
  obtain ⟨y,hy,hmap⟩ := compactPeriodDeck_openPoint .gaussian p hp z hz
    ((orderedPointOfCharacter p χ).1 (g.1 i))
  change schemeComplexPoints.map (compactPeriodDeckOver .gaussian p hp z hz).hom
    (compactPeriodPathInclusion .gaussian p hp ((orderedPointOfCharacter p χ).1 (g.1 i))) =
      compactPeriodPathInclusion .gaussian p hp ((orderedPointOfCharacter p χ').1 i)
  rw [hmap]
  apply congrArg (compactPeriodPathInclusion .gaussian p hp)
  apply Subtype.ext
  rw [hy,hχ]
  refine Prod.ext rfl ?_
  dsimp only [z]
  rw [positivePrimitiveDeckRoot_gaussian]
  simpa only [permuteRoots,GaussianWeierstrassPointQuotient.coveringRoots,Fin.lastCases_castSucc] using
    (rotatedPoint_roots (orderedPointOfCharacter p χ) g.1 g.2 i.castSucc).symm

theorem orderedAffineCharacter_elliptic_matchingRotation
    (χ' : affineComplexPoints (OrderedAffineRing p)) (g : OrderedRotations)
    (hχ : orderedPointOfCharacter p χ' = rotatedPoint (orderedPointOfCharacter p χ) g.1 g.2)
    (t : compactCurve .E₀ ≅ compactCurve .E₀)
    (ht : t.hom ≫ compactStructureMap .E₀ = compactStructureMap .E₀)
    (hChart : (ellipticChartInclusion false).left ≫ t.hom =
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom ellipticAffineRotation.toRingHom) ≫
        (ellipticChartInclusion false).left) :
    let d : End (compactOver .E₀) := End.of (Over.homMk t.hom ht)
    affineSchemePointEquiv _ (χ.comp (ellipticAffineInclusion p)) ≫
      auxiliaryUnmarkedChartOver .E₀ ≫ (d^(3 * ∑ i, (g.2 i).val)).asHom =
    affineSchemePointEquiv _ (χ'.comp (ellipticAffineInclusion p)) ≫ auxiliaryUnmarkedChartOver .E₀ := by
  intro d
  obtain ⟨a,ha,ha'⟩ := orderedAffineCharacter_compactOrdinaryEllipticPoint p χ
  obtain ⟨b,hb,hb'⟩ := orderedAffineCharacter_compactOrdinaryEllipticPoint p χ'
  obtain ⟨w,hw,hw'⟩ := ellipticMatchingRotation_finitePoint t ht hChart a (∑ i, (g.2 i).val)
  rw [← Category.assoc, ha', hb']
  change schemeComplexPoints.map _ (finitePointInclusion .E₀ a) = finitePointInclusion .E₀ b
  rw [hw']
  apply congrArg (finitePointInclusion .E₀)
  apply Subtype.ext
  rw [hw,ha,hb,hχ]
  rfl

theorem orderedAffineCharacter_quartic_matchingRotation
    (χ' : affineComplexPoints (OrderedAffineRing p)) (g : OrderedRotations)
    (hχ : orderedPointOfCharacter p χ' = rotatedPoint (orderedPointOfCharacter p χ) g.1 g.2)
    (t : compactCurve .E_g ≅ compactCurve .E_g)
    (ht : t.hom ≫ compactStructureMap .E_g = compactStructureMap .E_g)
    (hGeneric : compactAuxiliaryGenericPoint .E_g ≫ t.hom =
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom gaussianAuxiliaryQuarticDeck.toRingHom) ≫
        compactAuxiliaryGenericPoint .E_g) :
    let d : End (compactOver .E_g) := End.of (Over.homMk t.hom ht)
    affineSchemePointEquiv _ (χ.comp (gaussianAffineInclusion p)) ≫
      auxiliaryUnmarkedChartOver .E_g ≫ (d^(g.2 3).val).asHom =
    affineSchemePointEquiv _ (χ'.comp (gaussianAffineInclusion p)) ≫ auxiliaryUnmarkedChartOver .E_g := by
  intro d
  obtain ⟨a,ha,ha'⟩ := orderedAffineCharacter_compactQuarticPoint p χ
  obtain ⟨b,hb,hb'⟩ := orderedAffineCharacter_compactQuarticPoint p χ'
  obtain ⟨w,hw,hw'⟩ := quarticMatchingRotation_finitePoint t ht hGeneric a (g.2 3).val
  rw [← Category.assoc, ha', hb']
  change schemeComplexPoints.map _ (finitePointInclusion .E_g a.val) = finitePointInclusion .E_g b.val
  rw [hw']
  have he : w = b := by
    apply (compactUnmarkedHomeomorph .E_g).injective
    apply gaussianCoordinates_injective
    apply Subtype.ext
    simp only [gaussianCoordinates, Homeomorph.symm_apply_apply]
    rw [hw,ha,hb,hχ]
    rfl
  rw [he]

#print axioms orderedAffineCharacter_compactCyclicPoint
#print axioms orderedAffineCharacter_compactOrdinaryEllipticPoint
#print axioms orderedAffineCharacter_compactQuarticPoint
#print axioms orderedAffineCharacter_cyclic_matchingRotation
#print axioms orderedAffineCharacter_elliptic_matchingRotation
#print axioms orderedAffineCharacter_quartic_matchingRotation

end
end MumfordUpstream.GaussianAuxiliaryCurves
