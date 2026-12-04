import MumfordUpstream.GaussianCompactMarkedFibre
import MumfordUpstream.GaussianWeierstrassProjective

/-! Projective compactification of the original fixed-parameter
Weierstrass chart used in the cubic comparison. -/

namespace MumfordUpstream.GaussianCompactCubicChart

open AlgebraicGeometry CategoryTheory Limits Polynomial
open Mumford.Cubic
open MumfordUpstream.GaussianAuxiliaryCurves MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.GaussianWeierstrassScheme MumfordUpstream.GaussianWeierstrassProjective
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.PiExponent.ProjectiveLine

noncomputable section

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem pullback_comp_mono {W X Y S T : Scheme} {a : W ⟶ X} {b : W ⟶ Y}
    {f : X ⟶ S} {g : Y ⟶ S} (h : IsPullback a b f g) (m : S ⟶ T) [Mono m] :
    IsPullback a b (f ≫ m) (g ≫ m) := by
  let c : PullbackCone (f ≫ m) (g ≫ m) :=
    PullbackCone.mk a b (by rw [← Category.assoc, h.w, Category.assoc])
  refine IsPullback.of_isLimit (c := c) (PullbackCone.IsLimit.mk _ (fun s =>
    h.lift s.fst s.snd ((cancel_mono m).mp (by simpa only [Category.assoc] using s.condition))) ?_ ?_ ?_)
  · intro s
    exact h.lift_fst _ _ _
  · intro s
    exact h.lift_snd _ _ _
  · intro s u h₀ h₁
    apply h.hom_ext
    · exact h₀.trans (h.lift_fst _ _ _).symm
    · exact h₁.trans (h.lift_snd _ _ _).symm

private theorem unitParameterChartOpen : IsOpenImmersion parameterUnitChartOver.left := by
  have h₀ : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap ℂ[X] ParameterUnitRing))) :=
    IsOpenImmersion.of_isLocalization (X : ℂ[X])
  have h₁ : IsOpenImmersion finiteParameterChartOver.left := chartMap_isOpenImmersion ℂ false
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap ℂ[X] ParameterUnitRing)) ≫
    finiteParameterChartOver.left)
  exact MorphismProperty.IsStableUnderComposition.comp_mem (P := @IsOpenImmersion) _ _ h₀ h₁

private abbrev punctured (r : RootParameterCharacter) :=
  Spec.map (CommRingCat.ofHom (rootOriginalCharacter r).toRingHom)

/-- The point on the original Gaussian parameter line determined by the
root character. Its nonzero finite coordinate is (c=r^2). -/
def gaussianOriginalParameterPoint (r : RootParameterCharacter) :
    Spec (.of ℂ) ⟶ compactPeriodParameterLine.left :=
  punctured r ≫ parameterUnitChartOver.left

variable (p : IncidenceIndex → ℂ)

theorem originalGaussianFibre_isPullback (r : RootParameterCharacter) :
    IsPullback (pullback.fst _ _ : originalGaussianFibre p r ⟶ (affineSchemeOver ℂ (WeierstrassOpenRing p)).left)
      (pullback.snd _ _) (gaussianWeierstrassParameter p).left (gaussianOriginalParameterPoint r) := by
  exact @pullback_comp_mono _ _ _ _ _ _ _ _ _
    (IsPullback.of_hasPullback
      (Spec.map (CommRingCat.ofHom (unitParameterAlgHom (weierstrassParameterUnit p)).toRingHom)) (punctured r))
    parameterUnitChartOver.left (@IsOpenImmersion.mono _ _ _ unitParameterChartOpen)

abbrev originalGaussianProjectiveFibre (r : RootParameterCharacter) :=
  pullback (gaussianWeierstrassProjectiveParameter p).left (gaussianOriginalParameterPoint r)

def originalGaussianProjectiveFibre_structure (r : RootParameterCharacter) :
    originalGaussianProjectiveFibre p r ⟶ Spec (.of ℂ) :=
  pullback.snd _ _

instance originalGaussianProjectiveFibre_proper (r : RootParameterCharacter) :
    IsProper (originalGaussianProjectiveFibre_structure p r) := by
  have : IsSeparated compactPeriodParameterLine.hom := inferInstanceAs (IsSeparated (structureMap ℂ))
  have : IsProper ((gaussianWeierstrassProjectiveParameter p).left ≫ compactPeriodParameterLine.hom) :=
    (gaussianWeierstrassProjectiveParameter p).w.symm ▸ gaussianWeierstrassProjective_isProper p
  have : IsProper (gaussianWeierstrassProjectiveParameter p).left :=
    IsProper.of_comp (gaussianWeierstrassProjectiveParameter p).left compactPeriodParameterLine.hom
  unfold originalGaussianProjectiveFibre_structure
  infer_instance

/-- The original fixed Weierstrass chart embeds in the corresponding fiber
of its projective closure. -/
def originalGaussianFibreProjectiveOpen (r : RootParameterCharacter) :
    originalGaussianFibre p r ⟶ originalGaussianProjectiveFibre p r :=
  (originalGaussianFibre_isPullback p r).isoPullback.hom ≫
    pullback.map _ _ _ _ (gaussianWeierstrassProjectiveOpen p).left (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans
        (congrArg Over.Hom.left (gaussianWeierstrassProjectiveOpen_parameter p)).symm)
      (by simp)

instance originalGaussianFibreProjectiveOpen_open (r : RootParameterCharacter) :
    IsOpenImmersion (originalGaussianFibreProjectiveOpen p r) := by
  unfold originalGaussianFibreProjectiveOpen
  refine MorphismProperty.IsStableUnderComposition.comp_mem (P := @IsOpenImmersion) _ _ inferInstance ?_
  exact MorphismProperty.pullbackMap (P := @IsOpenImmersion)
    (gaussianWeierstrassProjectiveOpen_isOpenImmersion p) (inferInstance : IsOpenImmersion (𝟙 (Spec (.of ℂ))))
    (congrArg Over.Hom.left (gaussianWeierstrassProjectiveOpen_parameter p)).symm
    (Category.id_comp (gaussianOriginalParameterPoint r)).symm

theorem originalGaussianFibreProjectiveOpen_structure (r : RootParameterCharacter) :
    originalGaussianFibreProjectiveOpen p r ≫ originalGaussianProjectiveFibre_structure p r =
      pullback.snd _ _ := by
  simp only [originalGaussianFibreProjectiveOpen, originalGaussianProjectiveFibre_structure, Category.assoc,
    pullback.map, pullback.lift_snd, Category.comp_id]
  exact (originalGaussianFibre_isPullback p r).isoPullback_hom_snd

/-- The actual marked fibre in a model carrying the original Gaussian
parameter. This is base change at the original value, before the
comparison with the fixed cubic. -/
def gaussianOriginalFibreLift (r : RootParameterCharacter)
    {W : Over (Spec (.of ℂ))} (f : W ⟶ compactPeriodParameterLine)
    (v : affineSchemeOver ℂ (WeierstrassOpenRing p) ⟶ W)
    (h : v ≫ f = gaussianWeierstrassParameter p) :
    originalGaussianFibre p r ⟶ pullback f.left (gaussianOriginalParameterPoint r) :=
  pullback.lift ((pullback.fst _ _ : originalGaussianFibre p r ⟶
      (affineSchemeOver ℂ (WeierstrassOpenRing p)).left) ≫ v.left)
    (pullback.snd _ _) (by
      rw [Category.assoc, ← Over.comp_left, h]
      exact (originalGaussianFibre_isPullback p r).w)

theorem gaussianOriginalFibreLift_isPullback (r : RootParameterCharacter)
    {W : Over (Spec (.of ℂ))} (f : W ⟶ compactPeriodParameterLine)
    (v : affineSchemeOver ℂ (WeierstrassOpenRing p) ⟶ W)
    (h : v ≫ f = gaussianWeierstrassParameter p) :
    IsPullback (pullback.fst _ _ : originalGaussianFibre p r ⟶
      (affineSchemeOver ℂ (WeierstrassOpenRing p)).left)
      (gaussianOriginalFibreLift p r f v h) v.left (pullback.fst f.left (gaussianOriginalParameterPoint r)) := by
  let a : originalGaussianFibre p r ⟶ (affineSchemeOver ℂ (WeierstrassOpenRing p)).left := pullback.fst _ _
  have hComm : a ≫ v.left =
      gaussianOriginalFibreLift p r f v h ≫ pullback.fst f.left (gaussianOriginalParameterPoint r) :=
    (pullback.lift_fst _ _ _).symm
  have hOuter : IsPullback a
      (gaussianOriginalFibreLift p r f v h ≫ pullback.snd f.left (gaussianOriginalParameterPoint r))
      (v.left ≫ f.left) (gaussianOriginalParameterPoint r) := by
    rw [← Over.comp_left, h, gaussianOriginalFibreLift, pullback.lift_snd]
    exact originalGaussianFibre_isPullback p r
  exact hOuter.of_bot hComm (IsPullback.of_hasPullback _ _)

theorem gaussianOriginalFibreLift_isOpenImmersion (r : RootParameterCharacter)
    {W : Over (Spec (.of ℂ))} (f : W ⟶ compactPeriodParameterLine)
    (v : affineSchemeOver ℂ (WeierstrassOpenRing p) ⟶ W) (hv : IsOpenImmersion v.left)
    (h : v ≫ f = gaussianWeierstrassParameter p) :
    IsOpenImmersion (gaussianOriginalFibreLift p r f v h) :=
  MorphismProperty.of_isPullback (gaussianOriginalFibreLift_isPullback p r f v h) hv

#print axioms originalGaussianFibreProjectiveOpen_open
#print axioms originalGaussianProjectiveFibre_proper
#print axioms gaussianOriginalFibreLift_isPullback
#print axioms gaussianOriginalFibreLift_isOpenImmersion

end

end MumfordUpstream.GaussianCompactCubicChart
