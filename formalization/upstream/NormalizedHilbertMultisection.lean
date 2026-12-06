import MumfordUpstream.PointedCurveCompactification
import MumfordUpstream.HilbertCurveBettiFibreClass
import MumfordUpstream.IntegralComplexAnalyticOpenPaths

/-! A normalized Hilbert multisection retains its prescribed points,
including at ramification points over the original parameter line. -/

namespace MumfordUpstream.CurveProjectiveHilbertFamilies

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open MumfordUpstream.PointedFiniteCurveNormalization
open MumfordUpstream.PolynomialFibrePrincipalOpen
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.IntersectionTheory.ProjectionFormula
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

private abbrev A := affineSchemeOver ℂ ℂ[X]
private abbrev Line := Spec (.of ℂ[X])

variable {X : Over Line} {B : Has.Core.ProjectivePresentation X} {P : Polynomial ℚ}
  (H : ProjectiveHilbertFamily B P) (D : H.Components)
  (R : IrreducibleCloseds (reducedSupportScheme (H.componentSupport D)))

abbrev hilbertCurveMap : reducedSupportScheme R ⟶ Line := reducedSupportι R ≫ H.componentMap D

abbrev hilbertCurveClassifying : reducedSupportScheme R ⟶ H.parameter.left :=
  reducedSupportι R ≫ reducedSupportι (H.componentSupport D)

abbrev normalizedHilbertParameter : Over Line :=
  normalizedCurveOverAffine (hilbertCurveMap H D R)

abbrev normalizedHilbertParameterOpen (d : ℂ[X]) : (normalizedHilbertParameter H D R).left.Opens :=
  (normalizedHilbertParameter H D R).hom ⁻¹ᵁ PrimeSpectrum.basicOpen d

abbrev normalizedHilbertSource (d : ℂ[X]) : Over Line :=
  Over.mk ((normalizedHilbertParameterOpen H D R d).ι ≫ (normalizedHilbertParameter H D R).hom)

def normalizedHilbertClassifyingMap (d : ℂ[X]) : normalizedHilbertSource H D R d ⟶ H.parameter :=
  Over.homMk ((normalizedHilbertParameterOpen H D R d).ι ≫
    Normalization.Scheme.normalizationMap (reducedSupportScheme R) ≫ hilbertCurveClassifying H D R)
    (by
      change ((normalizedHilbertParameterOpen H D R d).ι ≫
        Normalization.Scheme.normalizationMap (reducedSupportScheme R) ≫ hilbertCurveClassifying H D R) ≫
        H.parameter.hom = (normalizedHilbertParameterOpen H D R d).ι ≫
          Normalization.Scheme.normalizationMap (reducedSupportScheme R) ≫ hilbertCurveMap H D R
      simp only [hilbertCurveClassifying, hilbertCurveMap, ProjectiveHilbertFamily.componentMap, Category.assoc])

theorem exists_normalizedHilbertPoint
    [IsFinite (hilbertCurveMap H D R)] (hη : genericPoint Line ∈ Set.range (hilbertCurveMap H D R))
    (d : ℂ[X]) (c : ℂ) (hc : d.eval c ≠ 0)
    (a : Over.mk (evalPoint c) ⟶ H.parameter)
    (x : Spec (.of ℂ) ⟶ reducedSupportScheme R) (hx : x ≫ hilbertCurveClassifying H D R = a.left) :
    ∃ s : Over.mk (evalPoint c) ⟶ normalizedHilbertSource H D R d,
      s ≫ normalizedHilbertClassifyingMap H D R d = a := by
  let n := Normalization.Scheme.normalizationMap (reducedSupportScheme R)
  let p := hilbertCurveMap H D R
  let V := normalizedHilbertParameterOpen H D R d
  have hxP : x ≫ p = evalPoint c := by
    change x ≫ (hilbertCurveClassifying H D R ≫ H.parameter.hom) = _
    rw [← Category.assoc, hx]
    exact a.w
  obtain ⟨y, hy⟩ := normalization_lift_complex_point p hη x
  have hP : y ≫ (n ≫ p) = evalPoint c := by
    rw [← Category.assoc, hy, hxP]
  have hRange : Set.range y ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    change (y ≫ (n ≫ p)) t ∈ PrimeSpectrum.basicOpen d
    rw [hP]
    have ht : t = (⊥ : PrimeSpectrum ℂ) := Subsingleton.elim _ _
    rw [ht]
    change d ∉ RingHom.ker (Polynomial.evalRingHom c)
    rw [RingHom.mem_ker]
    exact hc
  let y₀ := IsOpenImmersion.lift V.ι y hRange
  have hy₀ : y₀ ≫ V.ι = y := IsOpenImmersion.lift_fac _ _ _
  let s : Over.mk (evalPoint c) ⟶ normalizedHilbertSource H D R d :=
    Over.homMk y₀ (by
      change y₀ ≫ V.ι ≫ n ≫ p = _
      rw [← Category.assoc y₀ V.ι, hy₀]
      exact hP)
  refine ⟨s, Over.OverMorphism.ext ?_⟩
  change y₀ ≫ (V.ι ≫ n ≫ hilbertCurveClassifying H D R) = _
  rw [← Category.assoc y₀ V.ι, hy₀, ← Category.assoc y n, hy, hx]

theorem normalizedHilbertSource_pathConnected
    [IsFinite (hilbertCurveMap H D R)] (hη : genericPoint Line ∈ Set.range (hilbertCurveMap H D R))
    (d : ℂ[X]) (s : schemeComplexPoints (hilbertCurveBase A.hom (normalizedHilbertSource H D R d))) :
    PathConnectedSpace (schemeComplexPoints (hilbertCurveBase A.hom (normalizedHilbertSource H D R d))) := by
  let p := hilbertCurveMap H D R
  let T := normalizedCurveOverComplex p
  let V := normalizedHilbertParameterOpen H D R d
  let e := openSchemePointHomeomorph T V
  let j : hilbertCurveBase A.hom (normalizedHilbertSource H D R d) ≅ openSchemeOver T V :=
    Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ (V.ι ≫ (normalizedHilbertParameter H D R).hom ≫ A.hom) =
        (V.ι ≫ (normalizedHilbertParameter H D R).hom) ≫ A.hom
      rw [Category.id_comp, Category.assoc])
  let j₀ := (TopCat.homeoOfIso (schemeComplexPointsFunctor.mapIso j)).trans e
  have hG := normalization_finite_curve_geometry p hη
  let hT : IsIntegral T.left := inferInstanceAs (IsIntegral (Normalization.Scheme.normalization (reducedSupportScheme R)))
  have hFT : LocallyOfFiniteType T.hom := by
    have hs : Smooth T.hom := by
      change Smooth ((Normalization.Scheme.normalizationMap (reducedSupportScheme R) ≫ p) ≫ A.hom)
      rw [Category.assoc]
      exact hG.2.1.smooth
    let : Smooth T.hom := hs
    infer_instance
  let : PathConnectedSpace (schemeAnalyticOpen T V) :=
    IntegralComplexAnalyticOpenPaths.integralComplexAnalyticOpen_pathConnected T hT hFT V ⟨j₀ s⟩
  exact j₀.symm.surjective.pathConnectedSpace j₀.symm.continuous

theorem normalizedHilbertSource_geometry
    [IsFinite (hilbertCurveMap H D R)] (hη : genericPoint Line ∈ Set.range (hilbertCurveMap H D R))
    (d : ℂ[X]) (s : schemeComplexPoints (hilbertCurveBase A.hom (normalizedHilbertSource H D R d))) :
    let T := hilbertCurveBase A.hom (normalizedHilbertSource H D R d)
    ∃ hI : IsIntegral T.left, letI := hI; Smooth T.hom ∧ IsNoetherian T.left ∧
      TranscendenceDimension.schemeTranscendenceDimension T.hom = 1 := by
  let p := hilbertCurveMap H D R
  let N := normalizedCurveOverComplex p
  let T := hilbertCurveBase A.hom (normalizedHilbertSource H D R d)
  let V := normalizedHilbertParameterOpen H D R d
  let n := Normalization.Scheme.normalizationMap (reducedSupportScheme R)
  let hN : IsIntegral (normalizedHilbertParameter H D R).left :=
    inferInstanceAs (IsIntegral (Normalization.Scheme.normalization (reducedSupportScheme R)))
  let : IsIntegral N.left := hN
  let : IsIntegral (normalizedHilbertParameter H D R).left := hN
  let : Nonempty T.left := ⟨schemeComplexPoints.underlying s⟩
  let : Nonempty V.toScheme := inferInstanceAs (Nonempty T.left)
  let hT : IsIntegral T.left := isIntegral_of_isOpenImmersion V.ι
  have hG := normalization_finite_curve_geometry p hη
  let : IsFinite n := hG.1
  let : IsFinite (n ≫ p) := inferInstance
  let : CompactSpace N.left := QuasiCompact.compactSpace_of_compactSpace (n ≫ p)
  let : IsLocallyNoetherian N.left := LocallyOfFiniteType.isLocallyNoetherian (n ≫ p)
  let : IsLocallyNoetherian (normalizedHilbertParameter H D R).left := inferInstanceAs (IsLocallyNoetherian N.left)
  let : CompactSpace (normalizedHilbertParameter H D R).left := inferInstanceAs (CompactSpace N.left)
  let hN₀ : IsNoetherian (normalizedHilbertParameter H D R).left := ⟨⟩
  let : IsNoetherian (normalizedHilbertParameter H D R).left := hN₀
  let : IsLocallyNoetherian T.left := LocallyOfFiniteType.isLocallyNoetherian V.ι
  let : CompactSpace T.left := QuasiCompact.compactSpace_of_compactSpace V.ι
  let : IsNoetherian T.left := ⟨⟩
  have hdN : TranscendenceDimension.schemeTranscendenceDimension N.hom = 1 := by
    change TranscendenceDimension.schemeTranscendenceDimension ((n ≫ p) ≫ A.hom) = _
    rw [Category.assoc]
    exact hG.2.2
  let : Smooth N.hom := by
    change Smooth ((n ≫ p) ≫ A.hom)
    rw [Category.assoc]
    exact hG.2.1.smooth
  have he : T.hom = V.ι ≫ N.hom := Category.assoc _ _ _
  change ∃ hI : IsIntegral T.left, letI := hI; Smooth T.hom ∧ IsNoetherian T.left ∧
    TranscendenceDimension.schemeTranscendenceDimension T.hom = 1
  let : IsIntegral T.left := hT
  refine ⟨hT, he.symm ▸ inferInstanceAs (Smooth (V.ι ≫ N.hom)), inferInstance, ?_⟩
  rw [he, OpenFunctionField.schemeTranscendenceDimension_openImmersion V.ι N.hom]
  exact hdN

#print axioms exists_normalizedHilbertPoint
#print axioms normalizedHilbertSource_pathConnected
#print axioms normalizedHilbertSource_geometry

end
end MumfordUpstream.CurveProjectiveHilbertFamilies
