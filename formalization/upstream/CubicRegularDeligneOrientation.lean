import MumfordUpstream.CubicRegularInjectiveOrientation
import MumfordUpstream.CubicRegularSupportedComplex
import Mumford.SingleDegreeNormalization

/-! # The regular supported complex with its geometric orientation in degree two -/

namespace MumfordUpstream.CubicRegularDeligneOrientation

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves
open Mumford.CurveDerivedPushforward Mumford.SingleDegreeNormalization
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicRegularAmbient
open MumfordUpstream.CubicRegularSupportedComplex MumfordUpstream.CubicRegularInjectiveOrientation
open MumfordUpstream.SupportedInjectiveCohomologyDeck
open OAI.AlgebraicTopology.Sheaf
open OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

private abbrev C := ModuleCat.{0} ℚ
private abbrev Ab := AddCommGrpCat.{0}
private abbrev X := ambientTop
private abbrev U := ambientRegularOpen
private abbrev W := ambientRegularTop
private abbrev D := W.Sheaf Ab
private abbrev O := ambientComplement
private abbrev i := regularCubicInclusion
private abbrev P := U.isOpenEmbedding.sheafPullback Ab
private abbrev RF := rationalSheafForget W
private abbrev B := RF.obj ((rationalSheafPushforward i).obj (constantRationalSheaf cubicRegularTop))
private abbrev B₀ := (TopCat.Sheaf.pushforward Ab i).obj
  ((constantSheaf (Opens.grothendieckTopology cubicRegularTop) Ab).obj (AddCommGrpCat.of ℚ))
private abbrev I := supportedInjectiveComplex X O

local instance : HasDerivedCategory D := HasDerivedCategory.standard _
local instance P_additive : P.Additive := OpenRestriction.TopCat.openSheafRestriction_additive X U

private abbrev K : CochainComplex.Plus D := ⟨(P.mapHomologicalComplex (.up ℤ)).obj I, ⟨0, by
  let F := OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside X O
  let M := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex X
  let : M.IsStrictlyGE 0 := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex_isStrictlyGE X
  let : F.Additive := by
    constructor
    intro A B f g
    apply (cancel_mono (Limits.kernel.ι _)).mp
    simp [F,sheafSectionsSupportedOutside,Preadditive.add_comp,Preadditive.comp_add]
  let : CochainComplex.IsStrictlyGE I 0 := by
    change CochainComplex.IsStrictlyGE ((F.mapHomologicalComplex (.up ℤ)).obj M) 0
    infer_instance
  infer_instance⟩⟩
private abbrev Q := DerivedCategory.Plus.Q (C := D)
private abbrev L := Q.obj K
private abbrev H := DerivedCategory.Plus.homologyFunctor D 2
private abbrev S := DerivedCategory.Plus.singleFunctor D 2
private abbrev t := DerivedCategory.Plus.TStructure.t (C := D)

/-- The restriction of the native additive supported complex to the
regular ambient open. -/
abbrev compactRegularSupportedDerived := L

private instance : L.IsLE 2 := by
  let e := compactCubicRegularSupportedComplexIso
  let : (S.obj B₀).IsLE 2 := inferInstance
  exact t.isLE_of_iso e.symm 2

private instance : L.IsGE 2 := by
  let e := compactCubicRegularSupportedComplexIso
  let : (S.obj B₀).IsGE 2 := inferInstance
  exact t.isGE_of_iso e.symm 2

private abbrev a := (DerivedCategory.homologyFunctorFactors D 2).app K.obj
private abbrev e := a ≪≫ compactRegularInjectiveOrientationIso.symm

/-- The regular restriction of the native supported complex is concentrated
in degree two, with the coefficient sheaf identified by the complex orientation. -/
def compactRegularOrientedSingleIso : L ≅ S.obj B :=
  singleDegreeIso L 2 ≪≫ S.mapIso e

/-- The derived single-degree comparison has exactly the normalized
geometric orientation as its degree-two map. -/
theorem compactRegularOrientedSingleIso_homology :
    H.map compactRegularOrientedSingleIso.hom ≫ (singleCohomologyIso D 2).hom.app B =
      e.hom := by
  let v := singleDegreeIso L 2
  let b := singleCohomologyIso D 2
  have h₁ : H.map (S.map e.hom) ≫ b.hom.app B = b.hom.app (H.obj L) ≫ e.hom :=
    b.hom.naturality e.hom
  have h₂ : H.map v.hom ≫ b.hom.app (H.obj L) = 𝟙 _ :=
    singleDegreeIso_homology_normalized L 2
  change H.map (v.hom ≫ S.map e.hom) ≫ b.hom.app B = e.hom
  rw [H.map_comp, Category.assoc, h₁, ← Category.assoc, h₂, Category.id_comp]

#print axioms compactRegularOrientedSingleIso_homology

end

end MumfordUpstream.CubicRegularDeligneOrientation
