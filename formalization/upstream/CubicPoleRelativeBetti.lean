import MumfordUpstream.CubicComplementBetti
import MumfordUpstream.CubicOddRelativeCohomology

/-! # The ordinary relative Betti class of the global pole complex -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory TopologicalSpace Set
open MumfordUpstream.CubicOddRelativeCohomology
open OAI.AlgebraicTopology.Cohomology.Singular OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev Y := ambientTop
private abbrev U : Set Y := ambientComplement
private abbrev e : Y ≅ Y := TopCat.isoOfHomeo ambientSignHomeomorphism
private abbrev hU : MapsTo e.hom U U := fun x hx => (ambientComplementSignHomeomorphism ⟨x, hx⟩).property
private abbrev eU : TopCat.of U ⟶ TopCat.of U :=
  OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles.subspaceMap e.hom hU

/-- The canonical complex Betti class of the two-term pole complex,
followed by the support sequence of the actual ambient pair. -/
def ambientPoleToRelativeBetti : (ambientHypercohomology 5).obj ambientPoleComplex ⟶
    relativeSingularCohomology C Y U 6 :=
  ambientPoleToComplementBetti ≫ relativeCohomologyConnecting C Y U 5

/-- Localization identifies the two actual odd complex Betti groups. -/
def complexOddRelativeBettiEquiv :
    negativeSubmodule (Functor.singularCohomologyPullback C eU 5).hom ≃ₗ[ℂ]
      negativeSubmodule (relativeSingularCohomologyMap C e.hom hU 6).hom :=
  compactCubicScalarOddRelativeEquiv ℂ

#print axioms ambientPoleToRelativeBetti
#print axioms complexOddRelativeBettiEquiv

end

end MumfordUpstream.CubicAmbientTopology
