import MumfordUpstream.CurveConstantExtension
import MumfordUpstream.SingularSheafPullback

/-! Naturality of the point-evaluation augmentation with rational
coefficients on the actual singular cochain sheaves. -/

namespace MumfordUpstream.RationalSingularAugmentationPullback

open CategoryTheory Limits Opposite TopologicalSpace
open Mumford.CurveConstantExtension Mumford.DeligneIntersectionComplex
open MumfordUpstream.SingularSheafPullback MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily
open OAI.AlgebraicGeometry.Comparison.Betti.ResolutionExactImage
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev C (X : TopCat.{0}) := LocallyConstantModuleSheaf.coefficientLocallyConstantSheaf Q X
private abbrev S (X : TopCat.{0}) := CoefficientSingularSheafResolution.coefficientSingularSheafComplex Q X

local instance (X : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ) := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{0} ℚ)) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

/-- Evaluation on zero simplices followed by the actual sheafification unit. -/
def rationalSingularAugmentation (X : TopCat.{0}) : C X ⟶ (S X).X 0 :=
  (sheafificationIso (C X)).hom ≫
    (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ)).map
      (LocallyConstantModuleSheaf.coefficientLocallyConstantAugmentation Q X)

private theorem rationalSingularAugmentation_hom (X : TopCat.{0}) :
    (rationalSingularAugmentation X).hom =
      LocallyConstantModuleSheaf.coefficientLocallyConstantAugmentation Q X ≫
        toSheafify (Opens.grothendieckTopology X) (singularCochainDegreePresheaf Q X 0) :=
  (toSheafify_naturality _ (LocallyConstantModuleSheaf.coefficientLocallyConstantAugmentation Q X)).symm

/-- The actual evaluation augmentation resolves the locally constant
rational sheaf on a strongly locally contractible space. -/
def rationalSingularResolution (X : TopCat.{0}) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] :
    OAI.AlgebraicGeometry.Comparison.Betti.ResolutionExactImage.Data (C X) := by
  let F := presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ)
  let : PreservesFiniteLimits F := by dsimp [F]; infer_instance
  let a := LocallyConstantModuleSheaf.coefficientLocallyConstantAugmentation Q X
  let d := (singularPresheafComplex Q X).d 0 1
  have ha : a ≫ d = 0 := CoefficientSingularSheafResolution.coefficientLocallyConstantAugmentation_d Q X
  have hm : F.map a ≫ (S X).d 0 1 = 0 := by
    change F.map a ≫ F.map d = 0
    rw [← F.map_comp, ha, F.map_zero]
  have hk := KernelFork.mapIsLimit _
    (CoefficientSingularSheafResolution.coefficientLocallyConstantAugmentation_kernel Q X) F
  let K : OAI.AlgebraicGeometry.Comparison.Betti.ResolutionExactImage.Data (F.obj (C X).obj) :=
    ⟨S X, F.map a, hm, hk, CoefficientSingularSheafResolution.coefficientSingularSheaf_exact Q X⟩
  exact changeSource K (sheafificationIso (C X))

theorem rationalSingularResolution_augmentation (X : TopCat.{0}) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] :
    (rationalSingularResolution X).augmentation = rationalSingularAugmentation X := rfl

/-- The sheaf morphism inducing pullback on rational singular cochains
also intertwines the ordinary constant coefficient units. -/
theorem rationalSingularAugmentation_pullback {X Y : TopCat.{0}} (f : X ⟶ Y) :
    rationalSingularAugmentation Y ≫ singularSheafDegreePullback Q f 0 =
      lcRestriction f ≫ (rationalSheafPushforward f).map (rationalSingularAugmentation X) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  let V := (Opens.map f).obj U.unop
  let a := (LocallyConstantModuleSheaf.coefficientLocallyConstantAugmentation Q Y).app U
  let b := (LocallyConstantModuleSheaf.coefficientLocallyConstantAugmentation Q X).app (op V)
  let u := (toSheafify (Opens.grothendieckTopology Y) (singularCochainDegreePresheaf Q Y 0)).app U
  let v := (toSheafify (Opens.grothendieckTopology X) (singularCochainDegreePresheaf Q X 0)).app (op V)
  let g := (singularSheafDegreePullback Q f 0).hom.app U
  let ℓ := (lcRestriction f).hom.app U
  let k := (singularPresheafDegreePullback Q f 0).app U
  have hY := congrArg (fun k => k.app U) (rationalSingularAugmentation_hom Y)
  have hX := congrArg (fun k => k.app (op V)) (rationalSingularAugmentation_hom X)
  have hP := congrArg (fun k => k.app U) (singularSheafDegreePullback_unit Q f 0)
  change (rationalSingularAugmentation Y).hom.app U = a ≫ u at hY
  change (rationalSingularAugmentation X).hom.app (op V) = b ≫ v at hX
  change u ≫ g = k ≫ v at hP
  change (rationalSingularAugmentation Y).hom.app U ≫ g =
    ℓ ≫ (rationalSingularAugmentation X).hom.app (op V)
  have h : ℓ ≫ b = a ≫ k :=
    Augmentation.locallyConstantToSingularZero_naturality Q (inverseImageOpenMap f U.unop)
  calc
    _ = (a ≫ u) ≫ g := congrArg (· ≫ g) hY
    _ = a ≫ (k ≫ v) := (Category.assoc a u g).trans (congrArg (a ≫ ·) hP)
    _ = (ℓ ≫ b) ≫ v := (Category.assoc a k v).symm.trans (congrArg (· ≫ v) h.symm)
    _ = _ := (Category.assoc ℓ b v).trans (congrArg (ℓ ≫ ·) hX.symm)

#print axioms rationalSingularAugmentation_pullback
#print axioms rationalSingularResolution_augmentation

end

end MumfordUpstream.RationalSingularAugmentationPullback
