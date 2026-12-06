import MumfordUpstream.GaussianNativeAffineProjections
import MumfordUpstream.GaussianWordOpenRestriction
import MumfordUpstream.GaussianCompactOpenOddTrace
import MumfordUpstream.ComplexSpanningOdd

/-! The original elliptic involution on the compact product restricts
to the covering sign on the ordered affine chart. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open CategoryTheory Module
open Mumford.Betti Mumford.Cubic Mumford.AbelianProducts Mumford.QuaternionHodgeStructure
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.GaussianWeierstrassScheme
open MumfordUpstream.GaussianWeierstrassPointQuotient MumfordUpstream.GaussianWeierstrassGraphComparison
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicGeometry.ComplexMultiplication OAI.AlgebraicGeometry.ComplexMultiplication.CM
open WeightOne.CM EmbeddingDecomposition.CM
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

private abbrev C (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :=
  auxiliaryCurveFactors (compactPeriodVariety .gaussian p hp) gaussianEllipticFactor

private theorem orderedTopChart_character (p : IncidenceIndex → ℂ)
    (χ : affineComplexPoints (OrderedAffineRing p)) :
    gaussianOrderedTopChart p (affineSchemePointEquiv _ χ) = orderedPointOfCharacter p χ := by
  unfold gaussianOrderedTopChart
  change orderedCharacterHomeomorph p ((affineSchemePointHomeomorph (OrderedAffineRing p)).symm
    (affineSchemePointHomeomorph (OrderedAffineRing p) χ)) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

private theorem orderedPointOfCharacter_sign (p : IncidenceIndex → ℂ)
    (χ χ' : affineComplexPoints (OrderedAffineRing p))
    (hχ : gaussianOrderedOdd p (affineSchemePointEquiv _ χ) = affineSchemePointEquiv _ χ') :
    let x := orderedPointOfCharacter p χ
    let y := orderedPointOfCharacter p χ'
    y.1 = x.1 ∧ y.2.1.val = (x.2.1.val.1, -x.2.1.val.2) ∧ y.2.2 = x.2.2 := by
  have h := congrArg (gaussianOrderedTopChart p) hχ
  rw [orderedTopChart_character] at h
  let e := gaussianOrderedTopChart p
  change e (e.symm _) = orderedPointOfCharacter p χ' at h
  rw [e.apply_symm_apply] at h
  rw [← h]
  change _ ∧ _ ∧ _
  rw [← orderedTopChart_character p χ]
  exact ⟨rfl, rfl, rfl⟩

private theorem orderedAffineCharacter_elliptic_sign (p : IncidenceIndex → ℂ)
    (χ χ' : affineComplexPoints (OrderedAffineRing p))
    (hχ : (orderedPointOfCharacter p χ').2.1.val =
      ((orderedPointOfCharacter p χ).2.1.val.1, -(orderedPointOfCharacter p χ).2.1.val.2))
    (t : compactCurve .E₀ ≅ compactCurve .E₀)
    (ht : t.hom ≫ compactStructureMap .E₀ = compactStructureMap .E₀)
    (hChart : (ellipticChartInclusion false).left ≫ t.hom =
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom ellipticAffineRotation.toRingHom) ≫
        (ellipticChartInclusion false).left) :
    let d : End (compactOver .E₀) := End.of (Over.homMk t.hom ht)
    (affineSchemePointEquiv _ (χ.comp (ellipticAffineInclusion p)) ≫
      auxiliaryUnmarkedChartOver .E₀) ≫ (d^2).asHom =
    affineSchemePointEquiv _ (χ'.comp (ellipticAffineInclusion p)) ≫ auxiliaryUnmarkedChartOver .E₀ := by
  intro d
  obtain ⟨a,ha,ha'⟩ := orderedAffineCharacter_compactOrdinaryEllipticPoint p χ
  obtain ⟨b,hb,hb'⟩ := orderedAffineCharacter_compactOrdinaryEllipticPoint p χ'
  obtain ⟨w,hw,hw'⟩ := ellipticRotation_power_finitePoint t ht hChart a 2
  rw [ha', hb']
  change schemeComplexPoints.map _ (finitePointInclusion .E₀ a) = finitePointInclusion .E₀ b
  rw [hw']
  apply congrArg (finitePointInclusion .E₀)
  apply Subtype.ext
  rw [hw, ha, hb, hχ]
  simp [neg_sq, Complex.I_sq]

private theorem orderedAffineCharacter_quartic_sign (p : IncidenceIndex → ℂ)
    (χ χ' : affineComplexPoints (OrderedAffineRing p))
    (hχ : (orderedPointOfCharacter p χ').2.2 = (orderedPointOfCharacter p χ).2.2) :
    affineSchemePointEquiv _ (χ.comp (gaussianAffineInclusion p)) ≫ auxiliaryUnmarkedChartOver .E_g =
      affineSchemePointEquiv _ (χ'.comp (gaussianAffineInclusion p)) ≫ auxiliaryUnmarkedChartOver .E_g := by
  obtain ⟨a,ha,ha'⟩ := orderedAffineCharacter_compactQuarticPoint p χ
  obtain ⟨b,hb,hb'⟩ := orderedAffineCharacter_compactQuarticPoint p χ'
  rw [ha', hb']
  apply congrArg (fun z : FiniteUnmarkedPoint .E_g => finitePointInclusion .E_g z.val)
  apply (compactUnmarkedHomeomorph .E_g).injective
  apply gaussianCoordinates_injective
  apply Subtype.ext
  simp only [gaussianCoordinates, Homeomorph.symm_apply_apply]
  rw [ha, hb, hχ]

def gaussianCompactWordSign (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (d : ∀ i, End (gaussianEllipticFactor i).toOver) :
    (gaussianCompactBettiProduct p hp).toOver ⟶ (gaussianCompactBettiProduct p hp).toOver :=
  curveProductMap (C p hp) (C p hp) (gaussianSignMaps p hp d)

theorem gaussianCompactWordSign_compatible (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (t : compactCurve .E₀ ≅ compactCurve .E₀)
    (ht : t.hom ≫ compactStructureMap .E₀ = compactStructureMap .E₀)
    (hChart : (ellipticChartInclusion false).left ≫ t.hom =
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom ellipticAffineRotation.toRingHom) ≫
        (ellipticChartInclusion false).left)
    (s : compactCurve .E_g ≅ compactCurve .E_g)
    (hs : s.hom ≫ compactStructureMap .E_g = compactStructureMap .E_g)
    (x : gaussianOrderedTop p) :
    let d := gaussianEllipticMatchingActions t ht s hs
    schemeComplexPoints.map (gaussianCompactBettiOpen p hp) (gaussianOrderedOdd p x) =
      schemeComplexPoints.map (gaussianCompactWordSign p hp d)
        (schemeComplexPoints.map (gaussianCompactBettiOpen p hp) x) := by
  intro d
  obtain ⟨χ,rfl⟩ := (affineSchemePointEquiv (OrderedAffineRing p)).surjective x
  obtain ⟨χ',hχ⟩ := (affineSchemePointEquiv (OrderedAffineRing p)).surjective
    (gaussianOrderedOdd p (affineSchemePointEquiv _ χ))
  obtain ⟨hc,he,hg⟩ := orderedPointOfCharacter_sign p χ χ' hχ.symm
  rw [← gaussianNativeAffineOpen_eq_compactBettiOpen, ← hχ]
  symm
  change (affineSchemePointEquiv _ χ ≫ gaussianNativeAffineOpen p hp) ≫ gaussianCompactWordSign p hp d =
    affineSchemePointEquiv _ χ' ≫ gaussianNativeAffineOpen p hp
  apply curveProduct_hom_ext (C p hp)
  intro i
  simp only [Category.assoc, gaussianCompactWordSign, curveProductMap_projection]
  erw [gaussianNativeAffineOpen_character_projection_assoc p hp χ i]
  erw [gaussianNativeAffineOpen_character_projection p hp χ' i]
  fin_cases i
  · change ((affineSchemePointEquiv _ (χ.comp (orderedCurveAffineInclusion p 0)) ≫
        compactPeriodUnbranchedOpenOver .gaussian p hp) ≫ 𝟙 _) =
      affineSchemePointEquiv _ (χ'.comp (orderedCurveAffineInclusion p 0)) ≫
        compactPeriodUnbranchedOpenOver .gaussian p hp
    rw [Category.comp_id, orderedAffineCharacter_compactCyclicPoint, orderedAffineCharacter_compactCyclicPoint, hc]
  · change ((affineSchemePointEquiv _ (χ.comp (orderedCurveAffineInclusion p 1)) ≫
        compactPeriodUnbranchedOpenOver .gaussian p hp) ≫ 𝟙 _) =
      affineSchemePointEquiv _ (χ'.comp (orderedCurveAffineInclusion p 1)) ≫
        compactPeriodUnbranchedOpenOver .gaussian p hp
    rw [Category.comp_id, orderedAffineCharacter_compactCyclicPoint, orderedAffineCharacter_compactCyclicPoint, hc]
  · change ((affineSchemePointEquiv _ (χ.comp (orderedCurveAffineInclusion p 2)) ≫
        compactPeriodUnbranchedOpenOver .gaussian p hp) ≫ 𝟙 _) =
      affineSchemePointEquiv _ (χ'.comp (orderedCurveAffineInclusion p 2)) ≫
        compactPeriodUnbranchedOpenOver .gaussian p hp
    rw [Category.comp_id, orderedAffineCharacter_compactCyclicPoint, orderedAffineCharacter_compactCyclicPoint, hc]
  · exact orderedAffineCharacter_elliptic_sign p χ χ' he t ht hChart
  · change ((affineSchemePointEquiv _ (χ.comp (gaussianAffineInclusion p)) ≫
        auxiliaryUnmarkedChartOver .E_g) ≫ 𝟙 _) =
      affineSchemePointEquiv _ (χ'.comp (gaussianAffineInclusion p)) ≫ auxiliaryUnmarkedChartOver .E_g
    rw [Category.comp_id]
    exact orderedAffineCharacter_quartic_sign p χ χ' hg

#print axioms gaussianCompactWordSign_compatible

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev HBetti (X : TopCat.{0}) := Basic.singularCohomology Q X 5
private abbrev bpull {X Y : TopCat.{0}} (f : X ⟶ Y) :=
  Functor.singularCohomologyPullback Q f 5

private theorem bpull_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : HBetti Z) :
    bpull f (bpull g x) = bpull (f ≫ g) x :=
  (ConcreteCategory.congr_hom (Functor.singularCohomologyPullback_comp Q f g 5) x).symm

theorem compactGaussianWord_odd_on_open (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (d : ∀ i, End (gaussianEllipticFactor i).toOver)
    (x : (gaussianCompactBettiProduct p hp).rationalCohomology 5)
    (hOdd : pullback (gaussianCompactWordSign p hp d) 5 x = -x)
    (compat : ∀ z : gaussianOrderedTop p,
      schemeComplexPoints.map (gaussianCompactBettiOpen p hp) (gaussianOrderedOdd p z) =
        schemeComplexPoints.map (gaussianCompactWordSign p hp d)
          (schemeComplexPoints.map (gaussianCompactBettiOpen p hp) z)) :
    bpull (gaussianOrderedSign p)
      (bpull (schemeComplexPointsFunctor.map (gaussianCompactBettiOpen p hp)) x) =
      -bpull (schemeComplexPointsFunctor.map (gaussianCompactBettiOpen p hp)) x := by
  let a := gaussianOrderedSign p
  let j := schemeComplexPointsFunctor.map (gaussianCompactBettiOpen p hp)
  let s := schemeComplexPointsFunctor.map (gaussianCompactWordSign p hp d)
  have hs : a ≫ j = j ≫ s := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    exact compat
  change bpull a (bpull j x) = -bpull j x
  rw [bpull_comp, hs, ← bpull_comp]
  change (bpull j).hom (pullback (gaussianCompactWordSign p hp d) 5 x) = _
  rw [hOdd, map_neg]

private abbrev K := PrimitiveDeckField .gaussian
private abbrev V (p : IncidenceIndex → ℂ) (hp : Function.Injective p) := compactPeriodVariety .gaussian p hp
private abbrev P := gaussianCompactBettiProduct

variable {E : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [NumberField K] [NumberField.IsCMField K]
  [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ]

private abbrev σ : K →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ K ℂ
private abbrev ε := Mumford.QuadraticCompanion.chosenType (primitiveDeckField_finrank .gaussian) σ
private abbrev H (m : MarkedPeriod E) :=
  hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem

/-- The rational range of the marked normalized words restricts to odd
classes for the literal covering involution on the marked chart. -/
theorem gaussianCompactWordRange_odd_on_open (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (m : MarkedPeriod E) (B : CMKnownResults.CM.HodgeRealization (H m))
    (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (f : (V p hp).toOver ⟶ B.abelianVariety.toOver) (q : GaussianEllipticCompanionData σ R)
    {S : Type} [AddCommGroup S] [Module ℚ S]
    (T : S →ₗ[ℚ] (P p hp).rationalCohomology 5)
    (hspan : (T.baseChange ℂ).range = Submodule.span ℂ (Set.range
      (pulledProjectedWord m B R (C p hp) (auxiliaryCurveMaps m B R (V p hp) gaussianEllipticFactor f q.map) τ)))
    (x : S) :
    bpull (gaussianOrderedSign p)
      (bpull (schemeComplexPointsFunctor.map (gaussianCompactBettiOpen p hp)) (T x)) =
      -bpull (schemeComplexPointsFunctor.map (gaussianCompactBettiOpen p hp)) (T x) := by
  let d := gaussianEllipticMatchingActions q.ordinary q.ordinary_over q.quartic q.quartic_over
  have hOdd : pullback (gaussianCompactWordSign p hp d) 5 (T x) = -T x :=
    MumfordUpstream.ComplexSpanningInvariance.odd_on_rational_range T _ _ hspan
      (pulledGaussianProjectedWord_odd p hp m B R τ f q.map d (q.rotation_pullback 0)) x
  exact compactGaussianWord_odd_on_open p hp d (T x) hOdd
    (gaussianCompactWordSign_compatible p hp q.ordinary q.ordinary_over q.ordinary_chart
      q.quartic q.quartic_over)

#print axioms compactGaussianWord_odd_on_open
#print axioms gaussianCompactWordRange_odd_on_open

end
end MumfordUpstream.GaussianAuxiliaryCurves
