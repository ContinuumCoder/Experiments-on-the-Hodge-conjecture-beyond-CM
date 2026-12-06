import MumfordUpstream.GaussianRelativeProductFibreSheet
import MumfordUpstream.GaussianCompactSurfaceProjection
import MumfordUpstream.CurveSurfaceFibreSelectedSheet
import MumfordUpstream.ComplexPointPullback
import MumfordUpstream.GaussianRestrictedSchemePoints

/-! The selected parameter sheet of the compact surface correspondence
is the literal map from the original smooth Gaussian fibre. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Polynomial
open Mumford.Betti Mumford.Cubic Mumford.FiberBettiStalk
open Mumford.CurveFiberStalk
open Mumford.GeometricCorrespondences (nativeProduct nativeProductFst nativeProductSnd)
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CurveSmoothRelativeProductModel
open MumfordUpstream.CurveSurfaceActionFiber MumfordUpstream.CurveSurfaceFibreSelectedSheet
open MumfordUpstream.CurveFiniteSurfaceLeray
open MumfordUpstream.RelativeSupportPullback MumfordUpstream.BettiPushforwardOpen
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

private abbrev P := compactPeriodParameterLine
private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X]) (hg : g ≠ 0)
  {U V : CS} {r : U ⟶ V} {a : V ⟶ P} (D : CompletedHilbertMultisection r a g)
  {R : Variety} (F : R.toOver ⟶ (nativeProduct D.E Y.W).toOver)

private abbrev A := Y.parameter.left ⁻¹ᵁ (gaussianPrincipalParameterOpen g).opensRange
private abbrev Rp := relativeProductOpen D.parameter Y.parameter (A Y g)
private abbrev B := relativeProductOpenInclusion D.parameter Y.parameter (A Y g)
private abbrev X := gaussianPrincipalTotalOpen Y g
private abbrev f := gaussianPrincipalRestrictedMap Y g
private abbrev k := F ≫ nativeProductSnd D.E Y.W
private abbrev ell := F ≫ nativeProductFst D.E Y.W
private abbrev W := (Opens.map (pointsMap (k Y g D F))).obj (X Y g)
private abbrev p₀ := inverseImageOpenMap (pointsMap (k Y g D F)) (X Y g)

variable (hF : ell Y g D F ≫ D.parameter = k Y g D F ≫ Y.parameter)
  (j : Rp Y g D ⟶ R.toOver)
  (hj : j ≫ F = B Y g D ≫ relativeInclusion D.parameter Y.parameter)
  (hPB : IsPullback (relativeProductOpenSecond D.parameter Y.parameter (A Y g)).left j.left
    (A Y g).ι (k Y g D F).left)

private abbrev C := D.cover hg
private abbrev q := gaussianCompactSurfaceProjection Y g hg D (ell Y g D F) (k Y g D F) hF
private abbrev hq := gaussianCompactSurfaceProjection_over Y g hg D (ell Y g D F) (k Y g D F) hF
private abbrev ν := (C g hg D).ν

include hj hPB in
private theorem compactProjection_injective :
    Function.Injective (fun x : W Y g D F =>
      (schemeComplexPoints.map (ell Y g D F) x.val, schemeComplexPoints.map (k Y g D F) x.val)) := by
  let j₂ := relativeProductOpenSecond D.parameter Y.parameter (A Y g)
  let jX := openSchemeInclusion Y.W.toOver (A Y g)
  have hR := complexPoint_range_eq_preimage_of_pullback j₂ j jX (k Y g D F) hPB
  have existsLift (x : W Y g D F) :
      ∃ y : schemeComplexPoints (Rp Y g D), schemeComplexPoints.map j y = x.val := by
    apply hR.symm.subset
    rw [schemeComplexPoints.range_map_of_isOpenImmersion]
    change schemeComplexPoints.underlying (schemeComplexPoints.map (k Y g D F) x.val) ∈ Set.range (A Y g).ι
    rw [Scheme.Opens.range_ι]
    have hx : schemeComplexPoints.map (k Y g D F) x.val ∈ gaussianPrincipalTotalOpen Y g := x.property
    rw [gaussianPrincipalTotalOpen_eq_schemeAnalyticOpen] at hx
    exact hx
  intro x y h
  obtain ⟨x₀,hx⟩ := existsLift x
  obtain ⟨y₀,hy⟩ := existsLift y
  apply Subtype.ext
  rw [← hx,← hy]
  congr 1
  let i := B Y g D
  have e₁ : j ≫ ell Y g D F = i ≫ relativeFirst D.parameter Y.parameter := by
    rw [← Category.assoc,hj,Category.assoc,relativeInclusion_fst]
  have e₂ : j ≫ k Y g D F = i ≫ relativeSecond D.parameter Y.parameter := by
    rw [← Category.assoc,hj,Category.assoc,relativeInclusion_snd]
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change schemeComplexPoints.map (ell Y g D F) x.val = schemeComplexPoints.map (ell Y g D F) y.val at h₁
  change schemeComplexPoints.map (k Y g D F) x.val = schemeComplexPoints.map (k Y g D F) y.val at h₂
  rw [← hx,← hy,← schemeComplexPoints.map_comp,← schemeComplexPoints.map_comp,e₁] at h₁
  rw [← hx,← hy,← schemeComplexPoints.map_comp,← schemeComplexPoints.map_comp,e₂] at h₂
  apply Over.OverMorphism.ext
  apply (cancel_mono i.left).mp
  apply pullback.hom_ext
  · exact congrArg Over.Hom.left h₁
  · exact congrArg Over.Hom.left h₂

variable (c : ℂ) (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈
  (gaussianPrincipalParameterOpen g).opensRange) (M : GaussianSmoothFibre Y c)

private abbrev t := gaussianAnalyticFibreParameter g c hc
private abbrev x := fiberSpace (f Y g) (t g c hc)
private abbrev w := fiberSpace (p₀ Y g D F ≫ f Y g) (t g c hc)
private abbrev β := gaussianSmoothFibreAnalyticComparison Y g c hc M

variable (e : fiberSpace (ν g hg D) (t g c hc))

private abbrev eCompact : schemeComplexPoints D.E.toOver := e.val.val
private theorem ePara : schemeComplexPoints.map D.parameter (eCompact g hg D c hc e) = finiteParameterPoint c :=
  congrArg Subtype.val e.property

private abbrev j₀ := gaussianRelativeProductSheet Y g c hc M D.parameter (eCompact g hg D c hc e) (ePara g hg D c hc e)
private abbrev jj := j₀ Y g hg D c hc M e ≫ j

include hj in
private theorem sheetProjection_snd (x : M.F.analyticSpace) :
    schemeComplexPoints.map (k Y g D F) (schemeComplexPoints.map (jj Y g hg D j c hc M e) x) =
      (β Y g c hc M x).val.val := by
  let u := j₀ Y g hg D c hc M e
  have h₂ : j ≫ k Y g D F = B Y g D ≫ relativeSecond D.parameter Y.parameter := by
    rw [← Category.assoc,hj,Category.assoc,relativeInclusion_snd]
  rw [← schemeComplexPoints.map_comp]
  change schemeComplexPoints.map ((u ≫ j) ≫ k Y g D F) x = _
  rw [Category.assoc,h₂,gaussianRelativeProductSheet_snd]
  rfl

include hj in
private theorem sheetProjection_fst (x : M.F.analyticSpace) :
    schemeComplexPoints.map (ell Y g D F) (schemeComplexPoints.map (jj Y g hg D j c hc M e) x) =
      eCompact g hg D c hc e := by
  let u := j₀ Y g hg D c hc M e
  have h₁ : j ≫ ell Y g D F = B Y g D ≫ relativeFirst D.parameter Y.parameter := by
    rw [← Category.assoc,hj,Category.assoc,relativeInclusion_fst]
  rw [← schemeComplexPoints.map_comp]
  change schemeComplexPoints.map ((u ≫ j) ≫ ell Y g D F) x = _
  rw [Category.assoc,h₁,gaussianRelativeProductSheet_fst]
  apply Over.OverMorphism.ext
  change x.left ≫ M.F.toOver.hom ≫ (eCompact g hg D c hc e).left = (eCompact g hg D c hc e).left
  rw [← Category.assoc,x.w]
  exact Category.id_comp _

private def sheetPoint (z : x Y g c hc) : w Y g D F c hc := by
  let y := (β Y g c hc M).symm z
  let y₀ := schemeComplexPoints.map (jj Y g hg D j c hc M e) y
  have H : schemeComplexPoints.map (k Y g D F) y₀ = z.val.val :=
    (sheetProjection_snd Y g hg D F j hj c hc M e y).trans
    (congrArg (fun z : x Y g c hc => z.val.val) ((β Y g c hc M).apply_symm_apply z))
  let y₁ : W Y g D F := ⟨y₀,by
    change schemeComplexPoints.map (k Y g D F) y₀ ∈ X Y g
    rw [H]
    exact z.val.property⟩
  have hq : p₀ Y g D F y₁ = z.val := Subtype.ext H
  exact ⟨y₁,by
    change (f Y g) (p₀ Y g D F y₁) = _
    rw [hq]
    exact z.property⟩

/-- The selected sheet as a map into the true analytic covering fibre. -/
def gaussianCompactSurfaceFibreSheet : x Y g c hc ⟶ w Y g D F c hc :=
  TopCat.ofHom ⟨sheetPoint Y g hg D F j hj c hc M e,
    ((((schemeComplexPoints.continuous_map (jj Y g hg D j c hc M e)).comp
      (β Y g c hc M).symm.continuous)).subtype_mk _).subtype_mk _⟩

theorem gaussianCompactSurfaceFibreSheet_second :
    gaussianCompactSurfaceFibreSheet Y g hg D F j hj c hc M e ≫ fiberProjection (p := p₀ Y g D F) (f Y g) (t g c hc) =
      𝟙 _ := by
  apply TopCat.ext
  intro z
  apply Subtype.ext
  apply Subtype.ext
  exact (sheetProjection_snd Y g hg D F j hj c hc M e _).trans
    (congrArg (fun z : x Y g c hc => z.val.val) ((β Y g c hc M).apply_symm_apply z))

theorem gaussianCompactSurfaceFibreSheet_first (z : x Y g c hc) :
    surfaceFibreCurveProjection (f Y g) (q Y g hg D F hF) (ν g hg D) (hq Y g hg D F hF) (t g c hc)
      (gaussianCompactSurfaceFibreSheet Y g hg D F j hj c hc M e z) = e := by
  apply Subtype.ext
  apply Subtype.ext
  exact sheetProjection_fst Y g hg D F j hj c hc M e _

/-- The analytic section is the original algebraic sheet inclusion on
complex points in the compact total space. -/
theorem gaussianCompactSurfaceFibreSheet_inclusion :
    (TopCat.isoOfHomeo (β Y g c hc M)).hom ≫ gaussianCompactSurfaceFibreSheet Y g hg D F j hj c hc M e ≫
      fiberInclusion (p₀ Y g D F ≫ f Y g) (t g c hc) ≫ (W Y g D F).inclusion' =
        schemeComplexPointsFunctor.map (jj Y g hg D j c hc M e) := by
  apply TopCat.ext
  intro z
  change schemeComplexPoints.map (jj Y g hg D j c hc M e) ((β Y g c hc M).symm ((β Y g c hc M) z)) =
    schemeComplexPoints.map (jj Y g hg D j c hc M e) z
  rw [Homeomorph.symm_apply_apply]

include hPB in
theorem gaussianCompactSurfaceFibreSheet_unique (z : x Y g c hc) (l : w Y g D F c hc)
    (h₂ : fiberProjection (p := p₀ Y g D F) (f Y g) (t g c hc) l = z)
    (h₁ : surfaceFibreCurveProjection (f Y g) (q Y g hg D F hF) (ν g hg D) (hq Y g hg D F hF) (t g c hc) l = e) :
    l = gaussianCompactSurfaceFibreSheet Y g hg D F j hj c hc M e z := by
  apply Subtype.ext
  apply compactProjection_injective Y g D F j hj hPB
  apply Prod.ext
  · exact (congrArg (fun e : fiberSpace (ν g hg D) (t g c hc) => e.val.val) h₁).trans
      (sheetProjection_fst Y g hg D F j hj c hc M e _).symm
  · exact (congrArg (fun z : x Y g c hc => z.val.val) h₂).trans
      ((sheetProjection_snd Y g hg D F j hj c hc M e _).trans
        (congrArg (fun z : x Y g c hc => z.val.val) ((β Y g c hc M).apply_symm_apply z))).symm

#print axioms gaussianCompactSurfaceFibreSheet_second
#print axioms gaussianCompactSurfaceFibreSheet_first
#print axioms gaussianCompactSurfaceFibreSheet_unique
#print axioms gaussianCompactSurfaceFibreSheet_inclusion

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
