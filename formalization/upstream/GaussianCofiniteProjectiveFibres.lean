import MumfordUpstream.ProjectiveFibreVariety
import MumfordUpstream.GaussianFixedNormalizedIntegral
import MumfordUpstream.GaussianWeierstrassParameterDominance
import MumfordUpstream.GaussianSmoothParameterFamily
import MumfordUpstream.GaussianPrincipalParameterPoints

/-! The literal Gaussian marked chart is dense in the general smooth
projective fibre, so those fibres are integral. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Set
open Mumford.Betti Mumford.Cubic
open MumfordUpstream.GaussianCompactCubicChart MumfordUpstream.GaussianWeierstrassScheme
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.GaussianWeierstrassProjective
open MumfordUpstream.GaussianAuxiliaryCurves
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1950000

private abbrev B := compactPeriodParameterLine
private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase

def fibreOpenMap {U : CS} {W : Variety} (f : W.toOver ⟶ B) (i : U ⟶ W.toOver) (c : ℂ) :
    pullback (i ≫ f).left (finiteParameterPoint c).left ⟶ (complexProjectiveFibre f (finiteParameterPoint c)).left :=
  pullback.lift (pullback.fst _ _ ≫ i.left) (pullback.snd _ _) (by
    rw [Category.assoc, ← Over.comp_left]
    exact pullback.condition)

/-- Geometric density of the base change of a dense open on the general
fibres of a dominant finite-type map to a curve. The finite exceptional
set is measured in the ordinary affine coordinate of the line. -/
def GeneralFibreOpenDensity : Prop :=
  ∀ {U : CS} {W : Variety} (f : W.toOver ⟶ B) (_ : IsDominant f.left)
    (i : U ⟶ W.toOver) (_ : IsOpenImmersion i.left) (_ : DenseRange i.left),
    ∃ bad : Set ℂ, bad.Finite ∧ ∀ c ∉ bad, DenseRange (fibreOpenMap f i c)

/-- Smoothness over the complex field implies reducedness. -/
def SmoothComplexSchemeIsReduced : Prop :=
  ∀ {X : Scheme} (f : X ⟶ Spec (.of ℂ)), Smooth f → IsReduced X

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p)

theorem gaussianCompactChart_parameter : Y.openChart ≫ Y.parameter = gaussianWeierstrassParameter p := by
  rw [GaussianQuotientFamily.parameter, ← Category.assoc,Y.chartModel, gaussianWeierstrassProjectiveOpen_parameter]

theorem gaussianCompactParameter_isDominant : IsDominant Y.parameter.left :=
  gaussianMarkedModelParameter_isDominant p Y.model Y.openChart Y.chartModel

private abbrev O (c : ℂ) := pullback (Y.openChart ≫ Y.parameter).left (finiteParameterPoint c).left

private theorem originalToFibre_isPullback (c : ℂ) (r : RootParameterCharacter)
    (hr : rootOriginalCharacter r puncturedParameterCoordinate = c) :
    IsPullback (pullback.fst _ _ : originalGaussianFibre p r ⟶ (affineSchemeOver ℂ (WeierstrassOpenRing p)).left)
      (pullback.snd _ _) (Y.openChart ≫ Y.parameter).left (finiteParameterPoint c).left := by
  rw [gaussianCompactChart_parameter, ← hr, ← gaussianOriginalParameterPoint_eq_finite]
  exact originalGaussianFibre_isPullback p r

/-- This is the marked chart over the original value `c`, identified
with the base change of the actual dense chart of the total family. -/
def gaussianOriginalMarkedFibreIso (c : ℂ) (r : RootParameterCharacter)
    (hr : rootOriginalCharacter r puncturedParameterCoordinate = c) :
    originalGaussianFibre p r ≅ O Y c := (originalToFibre_isPullback Y c r hr).isoPullback

theorem gaussianOriginalMarkedFibreIso_structure (c : ℂ) (r : RootParameterCharacter)
    (hr : rootOriginalCharacter r puncturedParameterCoordinate = c) :
    (gaussianOriginalMarkedFibreIso Y c r hr).hom ≫ pullback.snd _ _ =
      (pullback.snd _ _ : originalGaussianFibre p r ⟶ Spec (.of ℂ)) :=
  (originalToFibre_isPullback Y c r hr).isoPullback_hom_snd

theorem gaussianOriginalMarkedFibreIso_fst (c : ℂ) (r : RootParameterCharacter)
    (hr : rootOriginalCharacter r puncturedParameterCoordinate = c) :
    (gaussianOriginalMarkedFibreIso Y c r hr).hom ≫ pullback.fst (Y.openChart ≫ Y.parameter).left
      (finiteParameterPoint c).left = pullback.fst _ _ :=
  (originalToFibre_isPullback Y c r hr).isoPullback_hom_fst

theorem gaussianFibreOpen_isIntegral (c : ℂ) (hc : c ≠ 0) : IsIntegral (O Y c) := by
  obtain ⟨r,hr,_⟩ := exists_rootParameterCharacter_of_ne_zero c hc
  let : IsIntegral (originalGaussianFibre p r) := gaussianOriginalMarkedFibre_isIntegral p r (hr.symm ▸ hc)
  let e := gaussianOriginalMarkedFibreIso Y c r hr
  let : Nonempty (O Y c) := ⟨e.hom (genericPoint (originalGaussianFibre p r))⟩
  exact isIntegral_of_isOpenImmersion e.inv

theorem gaussianCofinite_fibre_isIntegral_of_smooth (density : GeneralFibreOpenDensity)
    (smoothReduced : SmoothComplexSchemeIsReduced) :
    ∃ bad : Set ℂ, bad.Finite ∧ ∀ c ∉ bad,
      Smooth (complexProjectiveFibre Y.parameter (finiteParameterPoint c)).hom →
      IsIntegral (complexProjectiveFibre Y.parameter (finiteParameterPoint c)).left := by
  let : IsIntegral Y.W.toOver.left := inferInstanceAs (IsIntegral Y.W.carrier)
  let : IsOpenImmersion Y.openChart.left := Y.chartOpen
  let : IsIntegral (affineSchemeOver ℂ (WeierstrassOpenRing p)).left :=
    inferInstanceAs (IsIntegral (Spec (.of (WeierstrassOpenRing p))))
  have hDense : DenseRange Y.openChart.left := by
    apply (dense_iff_closure_eq.mpr (genericPoint_spec Y.W.toOver.left)).mono
    exact singleton_subset_iff.mpr ⟨genericPoint (affineSchemeOver ℂ (WeierstrassOpenRing p)).left,
      genericPoint_eq_of_isOpenImmersion Y.openChart.left⟩
  obtain ⟨bad,hbad,hD⟩ := density Y.parameter (gaussianCompactParameter_isDominant Y) Y.openChart Y.chartOpen hDense
  refine ⟨insert 0 bad,hbad.insert 0,fun c hc hS => ?_⟩
  have hne : c ≠ 0 := fun e => hc (Or.inl e)
  let : IsIntegral (O Y c) := gaussianFibreOpen_isIntegral Y c hne
  let h := hD c (fun hb => hc (Or.inr hb))
  let S := (complexProjectiveFibre Y.parameter (finiteParameterPoint c)).left
  let : Smooth (complexProjectiveFibre Y.parameter (finiteParameterPoint c)).hom := hS
  let : IsReduced S := smoothReduced (complexProjectiveFibre Y.parameter (finiteParameterPoint c)).hom hS
  let j := fibreOpenMap Y.parameter Y.openChart c
  have hi : IsIrreducible (range j) := by
    have H := (IrreducibleSpace.isIrreducible_univ (O Y c)).image j j.continuous.continuousOn
    rwa [Set.image_univ] at H
  have hall : IsIrreducible (univ : Set S) := h.closure_eq ▸ hi.closure
  let : IrreducibleSpace S := irreducibleSpace_def _ |>.mpr hall
  exact isIntegral_of_irreducibleSpace_of_isReduced S

/-- Generic smoothness is applied to the morphism given by the original
Weierstrass coordinate, and base change to an actual complex point. -/
theorem gaussianCofinite_fibre_smooth (genericSmoothness : GenericSmoothnessOverComplexProjectiveLine) :
    ∃ bad : Set ℂ, bad.Finite ∧ ∀ c ∉ bad,
      Smooth (complexProjectiveFibre Y.parameter (finiteParameterPoint c)).hom := by
  let d := gaussianCompactParameter_isDominant Y
  obtain ⟨g,hg,_,M,a,b,hCart,hSm,hProper,hOpen⟩ := exists_gaussianSmoothProperPrincipalRestriction
    genericSmoothness Y.W Y.parameter d.denseRange
  refine ⟨{c : ℂ | g.eval c = 0},finite_gaussianPrincipalParameterExcluded g hg,fun c hc => ?_⟩
  let z := (gaussianPrincipalParameterHomeomorph g).symm ⟨c,hc⟩
  have hz : z.left ≫ gaussianPrincipalParameterOpen g = (finiteParameterPoint c).left := by
    have h := gaussianPrincipalParameterHomeomorph_over g z
    rw [(gaussianPrincipalParameterHomeomorph g).apply_symm_apply] at h
    exact congrArg Over.Hom.left h
  let k := pullback.snd a z.left
  let : Smooth a := hSm
  let : Smooth k := inferInstanceAs (Smooth (pullback.snd a z.left))
  have hSq := (((IsPullback.of_hasPullback a z.left).flip).paste_vert hCart).flip
  rw [hz] at hSq
  let e := hSq.isoPullback
  have he : e.hom ≫ pullback.snd Y.parameter.left (finiteParameterPoint c).left = k := hSq.isoPullback_hom_snd
  change Smooth (pullback.snd Y.parameter.left (finiteParameterPoint c).left)
  have hEq : pullback.snd Y.parameter.left (finiteParameterPoint c).left = e.inv ≫ k := by rw [← he,Iso.inv_hom_id_assoc]
  rw [hEq]
  infer_instance

#print axioms gaussianFibreOpen_isIntegral
#print axioms gaussianCofinite_fibre_isIntegral_of_smooth
#print axioms gaussianCofinite_fibre_smooth

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
