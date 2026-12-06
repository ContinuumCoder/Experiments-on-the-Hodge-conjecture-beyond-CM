import MumfordUpstream.GaussianNormalizedHilbertGlobalClass
import MumfordUpstream.CompactRelativeProductTopology
import MumfordUpstream.GaussianAffineFibreComparison

/-! Identification of the two projections of the actual Hilbert
fibre with those of the compact analytic Cartesian square. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open Mumford.Betti Mumford.Cubic Mumford.FiberBettiStalk Mumford.CurveFiberStalk
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CurveProjectiveHilbertFamilies
open MumfordUpstream.PointedFiniteCurveNormalization
open MumfordUpstream.CurveSmoothRelativeProductModel
open MumfordUpstream.RationalDirectImageOpenBaseChange
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

private abbrev A := gaussianAffineParameterLine
private abbrev L := compactPeriodParameterLine
private abbrev V (d : ℂ[X]) := (gaussianPrincipalParameterOpen d).opensRange
private abbrev map {X S : Over ProjectiveSpace.complexBase} (f : X ⟶ S) :=
  schemeComplexPointsFunctor.map f
private instance : IsSeparated L.hom :=
  inferInstanceAs (IsSeparated (OAI.PiExponent.ProjectiveLine.structureMap ℂ))

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) {g : ℂ[X]}
  {c₀ : ℂ} {F₀ : GaussianSmoothFibre Y c₀} {B₀ : DimensionCycleSupport F₀.F 2}
  (M : GaussianSurfaceMultisection Y F₀ g B₀) (d : ℂ[X])
  {E : Variety} (b : E.toOver ⟶ L)
  (i : normalizedCurveOverComplex (hilbertCurveMap M.hilbertFamily M.component M.multisection) ⟶ E.toOver)

private abbrev T := gaussianNormalizedHilbertSource Y M d
private abbrev N := normalizedHilbertParameter M.hilbertFamily M.component M.multisection
private abbrev n := (normalizedHilbertParameterOpen M.hilbertFamily M.component M.multisection d).ι
private abbrev W := relativeProductOpen b Y.parameter (Y.parameter.left ⁻¹ᵁ V d)
private abbrev k := relativeProductOpenInclusion b Y.parameter (Y.parameter.left ⁻¹ᵁ V d)
private abbrev Z := gaussianNormalizedHilbertTotal Y M d
private abbrev hPartial := @normalizedHilbertAmbientOverIso p Y M.1 M.hilbertFamily M.component M.multisection d E b i
private abbrev U := gaussianPrincipalAnalyticParameter d
abbrev gaussianNormalizedHilbertCompactAnalyticBase := relativeProductOpenParameter b (U d)
private abbrev C := gaussianNormalizedHilbertCompactAnalyticBase d b
abbrev gaussianNormalizedHilbertCompactAnalyticTotal := expOpen (map (relativeFirst b Y.parameter)) (C d b)
private abbrev X := gaussianNormalizedHilbertCompactAnalyticTotal Y d b
abbrev gaussianNormalizedHilbertCompactAnalyticProjection := restrictedMap (map (relativeFirst b Y.parameter)) (C d b)
abbrev gaussianNormalizedHilbertAnalyticBaseMap := baseMapOnOpens (b := map b) (le_refl (C d b))
abbrev gaussianNormalizedHilbertAnalyticTotalMap :=
  totalMapOnOpens (relativeProductAnalyticSquare b Y.parameter) (le_refl (C d b))

private theorem relativeAnalyticOpen_eq :
    schemeAnalyticOpen (relativeProduct b Y.parameter)
        ((relativeSecond b Y.parameter).left ⁻¹ᵁ (Y.parameter.left ⁻¹ᵁ V d)) = X Y d b := by
  apply Opens.ext
  ext x
  change schemeComplexPoints.map Y.parameter (schemeComplexPoints.map (relativeSecond b Y.parameter) x) ∈
      schemeAnalyticOpen L (V d) ↔
    schemeComplexPoints.map b (schemeComplexPoints.map (relativeFirst b Y.parameter) x) ∈ U d
  rw [← gaussianPrincipalAnalyticParameter_eq_schemeAnalyticOpen,
    ← schemeComplexPoints.map_comp, ← schemeComplexPoints.map_comp, relative_over]

variable (h : IsPullback (N Y M).hom i.left finiteParameterChartOver.left b.left)

def normalizedHilbertAmbientHomeomorph : schemeComplexPoints (Z Y M d) ≃ₜ X Y d b :=
  (TopCat.homeoOfIso (schemeComplexPointsFunctor.mapIso (hPartial Y M d b i h))).trans
    ((openSchemePointHomeomorph (relativeProduct b Y.parameter) _).trans
      (Homeomorph.setCongr (congrArg SetLike.coe (relativeAnalyticOpen_eq Y d b))))

theorem normalizedHilbertAmbientHomeomorph_val (x : schemeComplexPoints (Z Y M d)) :
    (normalizedHilbertAmbientHomeomorph Y M d b i h x).val =
      schemeComplexPoints.map ((hPartial Y M d b i h).hom ≫ k Y d b) x := by
  rw [schemeComplexPoints.map_comp]
  exact openSchemePointHomeomorph_val _ _ _

private def normalizedSourceToAffine : gaussianNormalizedHilbertBase Y M d ⟶ A :=
  Over.homMk (T Y M d).hom rfl

private def normalizedSourceToCompact : gaussianNormalizedHilbertBase Y M d ⟶ E.toOver :=
  Over.homMk (n Y M d ≫ i.left) (by
    change (n Y M d ≫ i.left) ≫ E.toOver.hom = ((n Y M d) ≫ (N Y M).hom) ≫ A.hom
    have hi : i.left ≫ E.toOver.hom = (N Y M).hom ≫ A.hom := i.w
    exact (Category.assoc _ _ _).trans ((congrArg (fun f => n Y M d ≫ f) hi).trans
      (Category.assoc _ _ _).symm))

include h in
private theorem normalizedSourceToCompact_over :
    normalizedSourceToCompact Y M d i ≫ b = normalizedSourceToAffine Y M d ≫ finiteParameterChartOver := by
  apply Over.OverMorphism.ext
  change (n Y M d ≫ i.left) ≫ b.left = ((n Y M d) ≫ (N Y M).hom) ≫ finiteParameterChartOver.left
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun f => (n Y M d) ≫ f) h.w.symm).trans (Category.assoc _ _ _).symm)

include h in
def normalizedHilbertPointInCompactOpen :
    C(schemeComplexPoints (gaussianNormalizedHilbertBase Y M d), C d b) := by
  let m := normalizedSourceToCompact Y M d i
  let a₀ := normalizedSourceToAffine Y M d
  have hm (x : schemeComplexPoints (gaussianNormalizedHilbertBase Y M d)) :
      schemeComplexPoints.map m x ∈ C d b := by
    have he : (m ≫ b) = a₀ ≫ finiteParameterChartOver := by
      exact normalizedSourceToCompact_over Y M d b i h
    have hx : schemeComplexPoints.map a₀ x ∈ gaussianAffineBaseOpen d := by
      change (T Y M d).hom (schemeComplexPoints.underlying x) ∈ PrimeSpectrum.basicOpen d
      exact (schemeComplexPoints.underlying x).property
    change schemeComplexPoints.map b (schemeComplexPoints.map m x) ∈ U d
    rw [← schemeComplexPoints.map_comp, he, schemeComplexPoints.map_comp]
    exact (gaussianAffineBaseOpenHomeomorph d ⟨_,hx⟩).property
  exact ⟨fun x => ⟨schemeComplexPoints.map m x,hm x⟩, (map m).hom.continuous.subtype_mk hm⟩

variable (c : ℂ) (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ V d)
  (F : GaussianSmoothFibre Y c) (s : Over.mk (gaussianFiniteFamilyPoint c) ⟶ T Y M d)

private abbrev sC := hilbertCurvePoint (gaussianAffinePoint c).w s
private abbrev tC := normalizedHilbertPointInCompactOpen Y M d b i h (sC Y M d c s)
private abbrev v := hilbertCurveFibreMap A.hom (gaussianAffinePoint c).w s F.F F.hilbertFibreIso F.hilbertFibreIso_over

theorem normalizedHilbertCompactParameter_eq :
    gaussianNormalizedHilbertAnalyticBaseMap d b (tC Y M d b i h c s) =
      gaussianAnalyticFibreParameter d c hc := by
  apply Subtype.ext
  apply Over.OverMorphism.ext
  change (s.left ≫ (normalizedSourceToCompact Y M d i).left) ≫ b.left = (finiteParameterPoint c).left
  have hm := congrArg Over.Hom.left (normalizedSourceToCompact_over Y M d b i h)
  change (normalizedSourceToCompact Y M d i).left ≫ b.left =
    (normalizedSourceToAffine Y M d).left ≫ finiteParameterChartOver.left at hm
  rw [Category.assoc, hm]
  change s.left ≫ (T Y M d).hom ≫ finiteParameterChartOver.left = _
  rw [← Category.assoc, s.w]
  exact gaussianFiniteFamilyPoint_over c

theorem normalizedHilbertFibrePoint_parameter (x : F.F.analyticSpace) :
    gaussianNormalizedHilbertCompactAnalyticProjection Y d b
      (normalizedHilbertAmbientHomeomorph Y M d b i h (schemeComplexPoints.map (v Y M d c F s) x)) =
      tC Y M d b i h c s := by
  apply Subtype.ext
  apply Over.OverMorphism.ext
  change (normalizedHilbertAmbientHomeomorph Y M d b i h
    (schemeComplexPoints.map (v Y M d c F s) x)).val.left ≫ (relativeFirst b Y.parameter).left =
      s.left ≫ (n Y M d ≫ i.left)
  rw [normalizedHilbertAmbientHomeomorph_val]
  change (x.left ≫ (v Y M d c F s).left ≫ (hPartial Y M d b i h).hom.left ≫ (k Y d b).left) ≫
      (relativeFirst b Y.parameter).left = _
  have hProjection := normalizedHilbertAmbientIso_toCurve Y M.hilbertFamily M.component M.multisection d b i h
  simp only [Category.assoc]
  rw [show (hPartial Y M d b i h).hom.left ≫ (k Y d b).left ≫ (relativeFirst b Y.parameter).left =
      Hilbert.Functor.ambientProjection (gaussianFiniteFamily Y) (T Y M d) ≫ n Y M d ≫ i.left from hProjection]
  have hV : (v Y M d c F s).left ≫ Hilbert.Functor.ambientProjection (gaussianFiniteFamily Y) (T Y M d) =
      F.F.structureMap ≫ s.left := (hilbertCurveFibreMap_isPullback A.hom (gaussianAffinePoint c).w
    s F.F F.hilbertFibreIso F.hilbertFibreIso_over).w
  rw [reassoc_of% hV]
  have hx : x.left ≫ F.F.structureMap = 𝟙 _ := x.w
  calc
    _ = (x.left ≫ F.F.structureMap) ≫ s.left ≫ n Y M d ≫ i.left := by simp only [Category.assoc]
    _ = _ := (congrArg (fun f => f ≫ s.left ≫ n Y M d ≫ i.left) hx).trans (Category.id_comp _)

theorem normalizedHilbertFibrePoint_family (x : F.F.analyticSpace) :
    gaussianNormalizedHilbertAnalyticTotalMap Y d b
      (normalizedHilbertAmbientHomeomorph Y M d b i h (schemeComplexPoints.map (v Y M d c F s) x)) =
      fiberInclusion (gaussianPrincipalRestrictedMap Y d) (gaussianAnalyticFibreParameter d c hc)
        (gaussianSmoothFibreAnalyticComparison Y d c hc F x) := by
  let y := fiberInclusion (gaussianPrincipalRestrictedMap Y d) (gaussianAnalyticFibreParameter d c hc)
    (gaussianSmoothFibreAnalyticComparison Y d c hc F x)
  let u := (gaussianAffineTotalOpenHomeomorph Y d).symm y
  have hu : schemeComplexPoints.map (gaussianAffineFamilyInclusion Y) u.val = y.val := by
    rw [← gaussianAffineTotalOpenHomeomorph_val, Homeomorph.apply_symm_apply]
  apply Subtype.ext
  apply Over.OverMorphism.ext
  change (normalizedHilbertAmbientHomeomorph Y M d b i h
    (schemeComplexPoints.map (v Y M d c F s) x)).val.left ≫ (relativeSecond b Y.parameter).left = y.val.left
  rw [normalizedHilbertAmbientHomeomorph_val, ← hu]
  have hu' : u.val.left = x.left ≫ F.hilbertFibreIso.hom ≫
      (prod.snd : Over.mk (gaussianFiniteFamilyPoint c) ⨯ gaussianFiniteFamily Y ⟶ gaussianFiniteFamily Y).left :=
    gaussianAffineFibreComparison_inclusion Y d c hc F x
  change _ = u.val.left ≫ (gaussianAffineFamilyInclusion Y).left
  rw [hu']
  change (x.left ≫ (v Y M d c F s).left ≫ (hPartial Y M d b i h).hom.left ≫ (k Y d b).left) ≫
      (relativeSecond b Y.parameter).left =
    (x.left ≫ F.hilbertFibreIso.hom ≫
      (prod.snd : Over.mk (gaussianFiniteFamilyPoint c) ⨯ gaussianFiniteFamily Y ⟶ gaussianFiniteFamily Y).left) ≫
      (gaussianAffineFamilyInclusion Y).left
  have hProjection := normalizedHilbertAmbientIso_toFamily Y M.hilbertFamily M.component M.multisection d b i h
  simp only [Category.assoc]
  rw [show (hPartial Y M d b i h).hom.left ≫ (k Y d b).left ≫ (relativeSecond b Y.parameter).left =
      (prod.snd : T Y M d ⨯ gaussianFiniteFamily Y ⟶ gaussianFiniteFamily Y).left ≫
        (gaussianAffineFamilyInclusion Y).left from hProjection]
  change x.left ≫ (F.hilbertFibreIso.hom ≫ Hilbert.Functor.ambientMap (gaussianFiniteFamily Y) s) ≫
      (prod.snd : T Y M d ⨯ gaussianFiniteFamily Y ⟶ gaussianFiniteFamily Y).left ≫
      (gaussianAffineFamilyInclusion Y).left = _
  rw [Category.assoc, Hilbert.AmbientProjections.ambientMap_second_assoc]

#print axioms normalizedHilbertCompactParameter_eq
#print axioms normalizedHilbertFibrePoint_parameter
#print axioms normalizedHilbertFibrePoint_family

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
