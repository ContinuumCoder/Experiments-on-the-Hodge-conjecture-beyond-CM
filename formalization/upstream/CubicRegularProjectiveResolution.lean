import MumfordUpstream.CubicMovingRegularSign
import MumfordUpstream.CubicAlgebraicInteriorCohomology
import MumfordUpstream.CubicAlgebraicProjectivePresentation
import MumfordUpstream.CubicWitnessInteriorOriginalLift
import MumfordUpstream.CubicFibreStrictSupport
import MumfordUpstream.CurveFibreCodimension
import MumfordUpstream.ProjectiveBoundaryAtlasPieces
import OAI.AlgebraicGeometry.Foundations.Scheme.OpenFunctionField
import OAI.AlgebraicTopology.Duality.Poincare.CompactSupportHomeomorph

/-! A projective equivariant resolution of the entire regular cubic and
the identification of its compact restriction image with interior cohomology. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory Limits Set Topology TopologicalSpace Opposite
open Mumford.Betti Mumford.CubicPlaneConfiguration
open MumfordUpstream.GaussianWeierstrassGraphComparison
open MumfordUpstream.CubicAlgebraicAmbient MumfordUpstream.CubicAlgebraicDivisorGlobal
open MumfordUpstream.PrincipalCurveFibre
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportCohomology
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportExcision
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportHomeomorph
open OAI.PiExponent.ProjectiveLine (structureMap)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2900000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev pt := schemeComplexPointsFunctor.obj
private abbrev A (q : CubicPlaneParameter) := coefficients q.rows q.2
private abbrev Z (q : CubicPlaneParameter) := cubicFamilyAlgebraicOver (A q)
private abbrev t (q : CubicPlaneParameter) := movingCubicAlgebraicSign (A q)

private theorem sign_sq (q : CubicPlaneParameter) : t q ≫ t q = 𝟙 _ :=
  Over.OverMorphism.ext (cubicDivisorSign_sq (A q))

variable (q : CubicPlaneParameter) (hJ : cubicProjectiveJacobianLocus (A q) =
  range (movingSectionAmbientPoint q.rows q.2))

private abbrev U := movingCubicRegularOver q hJ
private abbrev j := movingCubicRegularInclusion q hJ

private abbrev deletedPoint (k : Fin 2) : (Z q).left :=
  schemeComplexPoints.underlying (movingCubicPointHomeomorph (A q) (cubicFamilySingularFibrePoint q hJ k))

private theorem sign_fixed_deletedPoint (k : Fin 2) : (t q).left (deletedPoint q hJ k) = deletedPoint q hJ k := by
  let s := cubicFamilySingularFibrePoint q hJ k
  have hs : cubicFamilyFibreInvolution q s = s := by
    apply Subtype.ext
    exact ambientSign_movingSection q.rows q.2 k
  have ht := movingCubicPointHomeomorph_equivariant (A q) s
  change movingCubicPointHomeomorph (A q) (cubicFamilyFibreInvolution q s) =
    schemeComplexPoints.map (t q) (movingCubicPointHomeomorph (A q) s) at ht
  rw [hs] at ht
  exact congrArg schemeComplexPoints.underlying ht.symm

private theorem sign_preserves_regularRange :
    range ((j q hJ).left ≫ (t q).left) ⊆ range (j q hJ).left := by
  rintro _ ⟨x,rfl⟩
  rw [← Scheme.Hom.coe_opensRange]
  change (t q).left ((movingCubicRegularOpen q hJ).ι x) ∈ (movingCubicRegularOpen q hJ).ι.opensRange
  rw [(movingCubicRegularOpen q hJ).opensRange_ι]
  change (t q).left ((j q hJ).left x) ∉ movingCubicDeletedPoints q hJ
  rintro ⟨k,hk⟩
  change deletedPoint q hJ k = (t q).left ((j q hJ).left x) at hk
  have hh := congrArg (fun y => (t q).left y) hk
  have hsq := congrArg (fun a : Z q ⟶ Z q => a.left ((j q hJ).left x)) (sign_sq q)
  change (t q).left ((t q).left ((j q hJ).left x)) = (j q hJ).left x at hsq
  rw [sign_fixed_deletedPoint, hsq] at hh
  exact x.property ⟨k,hh⟩

/-- The actual algebraic involution of the regular cubic. -/
def movingCubicRegularAlgebraicSign : U q hJ ⟶ U q hJ := by
  let a := (j q hJ).left
  let f := IsOpenImmersion.lift a (a ≫ (t q).left) (sign_preserves_regularRange q hJ)
  refine Over.homMk f ?_
  rw [← (j q hJ).w, ← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, (t q).w]

theorem movingCubicRegularAlgebraicSign_comp :
    movingCubicRegularAlgebraicSign q hJ ≫ j q hJ = j q hJ ≫ t q :=
  Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)

theorem movingCubicRegularAlgebraicSign_sq :
    movingCubicRegularAlgebraicSign q hJ ≫ movingCubicRegularAlgebraicSign q hJ = 𝟙 _ := by
  let : Mono (j q hJ) := (Over.forget _).mono_of_mono_map (f := j q hJ)
    (inferInstanceAs (Mono (j q hJ).left))
  apply (cancel_mono (j q hJ)).1
  rw [Category.assoc, movingCubicRegularAlgebraicSign_comp, ← Category.assoc,
    movingCubicRegularAlgebraicSign_comp, Category.assoc, sign_sq, Category.comp_id, Category.id_comp]

theorem movingCubicRegularAlgebraicSign_points :
    schemeComplexPoints.map (movingCubicRegularAlgebraicSign q hJ) = movingCubicRegularSignHomeomorph q hJ := by
  funext x
  apply (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion (j q hJ)).injective
  change (x ≫ movingCubicRegularAlgebraicSign q hJ) ≫ j q hJ =
    movingCubicRegularSignHomeomorph q hJ x ≫ j q hJ
  rw [Category.assoc, movingCubicRegularAlgebraicSign_comp, ← Category.assoc,
    movingCubicRegularSignHomeomorph_inclusion]

/-- The compact-support forgetful image is contained in the ordinary
restriction image of any projective compactification of the same open. -/
theorem compactSupportForget_range_le_projectiveRestriction {V : CS} (W : Variety)
    (u : V ⟶ W.toOver) [IsOpenImmersion u.left] (n : ℕ) :
    (compactSupportedCohomologyForget Q (pt V) n).hom.range ≤ (schemeBettiMap Q n u).hom.range := by
  let X := pt W.toOver
  let Y := pt V
  let : T2Space X := inferInstanceAs (T2Space W.analyticSpace)
  let g := schemeComplexPointsFunctor.map u
  let h := schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion u
  let O : Opens X := ⟨range g,h.isOpen_range⟩
  let e : Y ≃ₜ O := h.isEmbedding.toHomeomorph
  let E : Y ≅ TopCat.of O := TopCat.isoOfHomeo e
  let i : TopCat.of O ⟶ X := Opens.inclusion' (X := X) O
  let s := compactSupportedCohomologyHomeomorphIso Q (X := Y) (Y := TopCat.of O) e n
  let f := compactSupportOpenExtension (X := X) O n ≫ compactSupportedCohomologyForget Q X n
  have heq : E.hom ≫ i = g := by
    apply TopCat.ext
    intro x
    rfl
  have hg : f ≫ schemeBettiMap Q n u = s.hom ≫ compactSupportedCohomologyForget Q Y n := by
    let p := Functor.singularCohomologyPullback Q E.hom n
    let r := Functor.singularCohomologyPullback Q i n
    let b := compactSupportOpenExtension (X := X) O n
    let c := compactSupportedCohomologyForget Q X n
    have hq : b ≫ c ≫ r = compactSupportedCohomologyForget Q (TopCat.of O) n :=
      compactSupportOpenExtension_forget_restrict O n
    change (b ≫ c) ≫ Functor.singularCohomologyPullback Q g n = _
    calc
      _ = (b ≫ c ≫ r) ≫ p := by
        rw [← heq,Functor.singularCohomologyPullback_comp]
        simp only [Category.assoc, r, p]
      _ = compactSupportedCohomologyForget Q (TopCat.of O) n ≫ p := congrArg (· ≫ p) hq
      _ = _ := (compactSupportedCohomologyHomeomorphIso_forget Q (X := Y) (Y := TopCat.of O) e n).symm
  rintro _ ⟨x,rfl⟩
  refine ⟨f (s.inv x),?_⟩
  have h := ConcreteCategory.congr_hom hg (s.inv x)
  simpa only [ConcreteCategory.comp_apply,s.inv_hom_id_apply] using h

/-- A projective equivariant marked resolution of the whole regular
open of the cubic, keeping the resolution degree equal to one there. -/
theorem exists_cubicRegularProjectiveResolution [IsIntegral (Z q).left] [Nonempty (U q hJ).left] :
    ∃ (W : Variety) (f : W.toOver ⟶ Z q) (u : U q hJ ⟶ W.toOver) (d : W.toOver ⟶ W.toOver),
      IsProper f.left ∧ IsOpenImmersion u.left ∧
      W.complexDimension = TranscendenceDimension.schemeTranscendenceDimension (Z q).hom ∧
      IsPullback (𝟙 (U q hJ).left) u.left (j q hJ).left f.left ∧
      d ≫ d = 𝟙 _ ∧ u ≫ d = movingCubicRegularAlgebraicSign q hJ ≫ u ∧
      Nonempty (CompactSNCBoundary W u) := by
  let : IsIntegral (U q hJ).left := isIntegral_of_isOpenImmersion (j q hJ).left
  let : IsDominant (j q hJ).left := isDominant_of_nonempty_open (j q hJ).left
  obtain ⟨W,f,u,d,hf,hu,_,hpb,hd,he,hD⟩ := equivariantProjectiveLogResolutionForInvolution
    (j q hJ) (movingCubicRegularAlgebraicSign q hJ) inferInstance inferInstance inferInstance
    (cubicFamilyAlgebraicOver_projectivePresentation (A q)) inferInstance inferInstance
    (movingCubicRegularAlgebraicSign_sq q hJ)
  let : IsOpenImmersion u.left := hu
  let : IsIntegral W.toOver.left := W.property
  have hUD := OpenFunctionField.schemeTranscendenceDimension_openImmersion (j q hJ).left (Z q).hom
  rw [(j q hJ).w] at hUD
  have hDim := OpenFunctionField.schemeTranscendenceDimension_openImmersion u.left W.toOver.hom
  rw [u.w] at hDim
  exact ⟨W,f,u,d,hf,hu,W.complexDimension_eq_transcendenceDimension.trans (hDim.symm.trans hUD),hpb,hd,he,hD⟩

/-- The restriction image from the actual projective resolution equals
the middle intersection cohomology image on the entire regular locus. -/
theorem cubicRegularProjectiveResolution_image_eq (decomp : IsolatedFourfoldDecompositionImage)
    [IsIntegral (Z q).left] [Nonempty (U q hJ).left] (W : Variety) (hW : W.complexDimension = 4)
    (f : W.toOver ⟶ Z q) (u : U q hJ ⟶ W.toOver) [IsOpenImmersion u.left]
    (hf : IsProper f.left) (hpb : IsPullback (𝟙 (U q hJ).left) u.left (j q hJ).left f.left) :
    (schemeBettiMap Q 4 u).hom.range = (cubicIH4ToAlgebraicRegularBetti q hJ).hom.range := by
  rw [cubicIH4ToAlgebraicRegularBetti_range]
  apply le_antisymm _ (compactSupportForget_range_le_projectiveRestriction W u 4)
  have h := decomp (j q hJ) (𝟙 (U q hJ)) inferInstance (cubicFamilyAlgebraicOver_proper q)
    inferInstance inferInstance (movingCubicRegularInclusion_points_compl_finite q hJ)
    inferInstance inferInstance W hW f u hf (by simpa only [Category.id_comp] using hpb)
  have hid : schemeBettiMap Q 4 (𝟙 (U q hJ)) = 𝟙 _ :=
    (schemeBettiFunctor Q 4).map_id (op (U q hJ))
  change (schemeBettiMap Q 4 u).hom.range ≤
    ((compactSupportedCohomologyForget Q (pt (U q hJ)) 4).hom.range).map
      (schemeBettiMap Q 4 (𝟙 (U q hJ))).hom at h
  simpa only [hid,ModuleCat.hom_id,Submodule.map_id] using h

#print axioms movingCubicRegularAlgebraicSign_points
#print axioms exists_cubicRegularProjectiveResolution
#print axioms cubicRegularProjectiveResolution_image_eq

end
end MumfordUpstream.CubicAmbientTopology
