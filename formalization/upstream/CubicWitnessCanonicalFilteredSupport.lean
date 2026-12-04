import MumfordUpstream.CubicWitnessHodgeFiltrationEndpoint
import MumfordUpstream.CubicIntrinsicSupportMapNormalization

/-! The filtered compact-cubic reduction uses the actual Betti
realization of the supported Hodge morphism. Its positive smooth
normal class determines the map on all of the compact witness.
The standard source of this morphism is the shifted dual in
Chen–Dirks–Mustaţă, J. Éc. polytech. Math. 11 (2024), §2.1, (6). -/

namespace MumfordUpstream.CubicIntrinsicOddComplement

open CategoryTheory TopologicalSpace
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicProjectiveTopology
open MumfordUpstream.CubicIntrinsicShiftedImageDeck MumfordUpstream.CubicSupportDeligneComparison
open MumfordUpstream.CubicNormalizedIntrinsicDeck MumfordUpstream.RelativeBettiCoefficientExtension
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local instance : HasDerivedCategory (ambientTop.Sheaf AddCommGrpCat.{0}) :=
  HasDerivedCategory.standard _

private abbrev δ := relativeCohomologyConnecting (ModuleCat.of ℂ ℂ) ambientTop
  (ambientComplement : Set ambientTop) 5

private abbrev SupportMorphism := compactShiftedAdditiveImage ⟶ compactCubicAdditiveSupportModel

private abbrev complexBettiMap (f : SupportMorphism) :=
  (relativeCohomologyCoefficientMap ℂ ambientTop (ambientComplement : Set ambientTop) 6).comp
    ((cubicIntrinsicSupportRationalMap f).baseChange ℂ)

/-- A filtered support morphism with the standard smooth normal
orientation gives the required vanishing for the actual compact
intersection cohomology. The relative arrow is identified by its
ordinary stalks before the Hodge filtration is used. -/
theorem witnessOddF3_zero_of_oriented_filtered_support
    (A : WitnessHodgeIdealTerms) (H : Pure compactWitnessIH4 4)
    (Fcompl : Submodule ℂ WitnessComplementBetti5) (Frel : Submodule ℂ WitnessRelativeBetti6)
    (hFcompl : Fcompl ≤ A.filteredBettiMap.hom.range) (f : SupportMorphism)
    (hOrientation : compactIntrinsicSupportHasPositiveNormalOrientation f)
    (hTate : (compactWitnessHodgeFiltration H 3).map (complexBettiMap f) ≤ Frel)
    (hStrict : Fcompl.map δ.hom = Frel ⊓ δ.hom.range) :
    compactWitnessHodgeFiltration H 3 ⊓ compactWitnessOddIH4 = ⊥ := by
  have hComparison : compactIntrinsicComplexIH4ToRelative = complexBettiMap f :=
    compactIntrinsicComplexIH4ToRelative_eq_of_normal_support f
      (compactIntrinsicSupport_hom_eq_of_regular_stalk_orientation f hOrientation)
  apply witnessOddF3_zero_of_localHodgeIdeals A (compactWitnessHodgeFiltration H)
    Fcompl Frel hFcompl _ hStrict
  rw [hComparison]
  exact (Submodule.map_mono inf_le_left).trans hTate

#print axioms witnessOddF3_zero_of_oriented_filtered_support

end
end MumfordUpstream.CubicIntrinsicOddComplement
