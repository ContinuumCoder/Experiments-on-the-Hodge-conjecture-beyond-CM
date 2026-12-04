import MumfordUpstream.CubicDivisorLocalOrientation
import MumfordUpstream.RationalOrientationSheaf
import MumfordUpstream.RelativeCohomologyComparison
import OAI.AlgebraicTopology.Support.RelativeCohomologyEq

/-! # The oriented local support line on the regular compact cubic -/

namespace MumfordUpstream.CubicNormalSupportSheaf

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicRelativePurity MumfordUpstream.CubicDivisorLocalOrientation
open MumfordUpstream.RationalOrientationSheaf
open MumfordUpstream.RelativeCohomologyComparison
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Support.RelativeCohomologyEq.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Complex normal orientation defines a morphism from the constant sheaf to the
degree-two rational relative cohomology sheaf of the compact cubic complement. -/
def compactCubicOrientationMap : constantRationalSheaf ambientTop ⟶ ambientDivisorCohomologySheaf 2 :=
  sectionConstantMap (ambientDivisorCohomologySheaf 2) compactCubicDivisorOrientation

/-- The actual orientation map generates the relative cohomology stalk of every regular
point in the real normal degree. -/
theorem compactCubicOrientationMap_stalk_isIso (a : CompactWitness) (ha : a ∈ compactWitnessRegularOpen) :
    IsIso ((rationalStalkFunctor (witnessInclusion a)).map compactCubicOrientationMap) :=
  sectionConstantMap_stalk_isIso (ambientDivisorCohomologySheaf 2) compactCubicDivisorOrientation
    (witnessInclusion a) (ambientDivisorCohomologySheafStalkIso 2 (witnessInclusion a) ≪≫
      compactWitnessRelativeCohomologyStalk_twoIso a ha)
    (compactCubicDivisorOrientation_germ_ne_zero a ha)

/-- Every relative cohomology stalk vanishes off the closed compact cubic. -/
theorem compactCubicRelativeStalk_isZero_off (n : ℕ) (x : ambientTop) (hx : x ∉ range witnessInclusion) :
    IsZero ((rationalStalkFunctor x).obj (ambientDivisorCohomologySheaf n)) := by
  let S : Set ambientTop := range witnessInclusion
  let V : Opens ambientTop := ⟨Sᶜ, witnessInclusion_isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let P := relativeCohomologyPresheaf (ModuleCat.of ℚ ℚ) ambientTop Sᶜ n
  let e := ambientDivisorCohomologySheafStalkIso n x
  apply e.isZero_iff.mpr
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply _root_.subsingleton_of_forall_eq 0
  intro a
  obtain ⟨W, hW, hxW, b, rfl⟩ := P.exists_le_germ_eq a (show x ∈ V from hx)
  let c := (supportRelativePresheafIso ambientTop S n).app (op W)
  have hC := neighborhoodSupportRelativeCohomology_subsingleton ambientTop S n (W : Set ambientTop) (fun _ hy => hW hy)
  let c' : (forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0}).obj (P.obj (op W)) ⟶ _ := c.hom
  have hc : Function.Injective c' := (AddCommGrpCat.mono_iff_injective _).mp inferInstance
  have hb : b = 0 := hc (@Subsingleton.elim _ hC (c' b) (c' 0))
  rw [hb]
  exact (P.germ W x hxW).hom.map_zero

#print axioms compactCubicOrientationMap_stalk_isIso
#print axioms compactCubicRelativeStalk_isZero_off

end

end MumfordUpstream.CubicNormalSupportSheaf
