import MumfordUpstream.CubicAmbientSeparation
import MumfordUpstream.CubicRelativePurity
import MumfordUpstream.LocalSupportInjective
import MumfordUpstream.RelativeCohomologyComparison

/-! # The supported injective model for the compact cubic -/

namespace MumfordUpstream.CubicInjectiveSupport

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open MumfordUpstream.CubicAmbientSeparation MumfordUpstream.CubicAmbientTopology
open MumfordUpstream.CubicRelativePurity MumfordUpstream.LocalSupportInjective
open MumfordUpstream.RelativeCohomologyComparison MumfordUpstream.CubicProjectiveTopology
open OAI.AlgebraicTopology.Support

noncomputable section

/-- Relative rational singular cohomology computes the cohomology sheaves of the
supported injective resolution on the compact ambient projective bundle. -/
def compactWitnessInjectiveSupportCohomologySheafIsoRelative (n : ℕ) :=
  @injectiveSupportCohomologySheafIsoRelative ambientTop compactAmbient_t2Space
    compactAmbient_open_paracompact compactAmbient_contractibleOpenBasis
    (Set.range witnessInclusion) witnessInclusion_isClosedEmbedding.isClosed_range n

private abbrev UQ : ModuleCat.{0} ℚ ⥤ AddCommGrpCat.{0} := forget₂ _ _

set_option backward.isDefEq.respectTransparency false in
local instance : (DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside ambientTop ambientComplement).Additive where
  map_add {F G} f g := by
    apply (cancel_mono (kernel.ι _)).1
    simp [DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside,
      Preadditive.add_comp, Preadditive.comp_add]

private abbrev additiveStalk (a : CompactWitness) := TopCat.Sheaf.forget AddCommGrpCat.{0} ambientTop ⋙
  TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (witnessInclusion a)

abbrev compactWitnessInjectiveSupportStalk (a : CompactWitness) (n : ℕ) :=
  (additiveStalk a).obj
    ((((DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside ambientTop ambientComplement).mapHomologicalComplex
      (.up ℤ)).obj (SingularFlasqueModel.Singular.rationalConstantInjectiveComplex ambientTop)).homology (n : ℤ))

/-- Compare the normalized support cohomology of the actual ambient injective
complex at a point with the relative rational cohomology of its neighborhoods. -/
def compactWitnessInjectiveSupportStalkIso (a : CompactWitness) (n : ℕ) :
    compactWitnessInjectiveSupportStalk a n ≅ UQ.obj (compactWitnessRelativeCohomologyStalk a n) :=
  (additiveStalk a).mapIso (compactWitnessInjectiveSupportCohomologySheafIsoRelative n) ≪≫
    supportRelativeStalkIso ambientTop (Set.range witnessInclusion) n (witnessInclusion a)

/-- In positive, zero and higher degrees other than two, all regular stalks
of the supported injective cohomology vanish. -/
theorem compactWitnessInjectiveSupportStalk_isZero (a : CompactWitness) (ha : a ∈ compactWitnessRegularOpen)
    (n : ℕ) (hn : n ≠ 2) : IsZero (compactWitnessInjectiveSupportStalk a n) :=
  (compactWitnessInjectiveSupportStalkIso a n).isZero_iff.mpr
    (UQ.map_isZero (compactWitnessRelativeCohomologyStalk_isZero a ha n hn))

/-- The degree-two regular stalk of the supported injective complex is the rational line. -/
def compactWitnessInjectiveSupportStalk_twoIso (a : CompactWitness) (ha : a ∈ compactWitnessRegularOpen) :
    compactWitnessInjectiveSupportStalk a 2 ≅ AddCommGrpCat.of ℚ :=
  compactWitnessInjectiveSupportStalkIso a 2 ≪≫ UQ.mapIso (compactWitnessRelativeCohomologyStalk_twoIso a ha)

#print axioms compactWitnessInjectiveSupportCohomologySheafIsoRelative
#print axioms compactWitnessInjectiveSupportStalk_isZero
#print axioms compactWitnessInjectiveSupportStalk_twoIso

end

end MumfordUpstream.CubicInjectiveSupport
