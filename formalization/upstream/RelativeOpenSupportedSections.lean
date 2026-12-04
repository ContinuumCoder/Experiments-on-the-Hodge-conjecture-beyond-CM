import MumfordUpstream.RelativeOpenDeRhamPresheaf
import OAI.Algebra.Homology.DerivedCategoryConeNaturality
import OAI.AlgebraicTopology.Cohomology.Singular.RelativeSupportedNaturality

/-! Comparisons on the presheaf of actual complexes with support. -/

namespace MumfordUpstream.RelativeOpenDeRhamCone

open CategoryTheory Opposite TopologicalSpace
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.Algebra.Homology.MappingCoconeShortExact.CochainComplex.mappingCocone
open OAI.Algebra.Homology.DerivedCategoryMapOf.CochainComplex.mappingCocone
open OAI.Algebra.Homology.DerivedCategoryConeNaturality.CochainComplex.mappingCocone

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

private abbrev C := ModuleCat.{0} ℂ
private abbrev coeff := ModuleCat.of ℂ ℂ
private abbrev extend := ComplexShape.embeddingUpNat.extendFunctor C
private abbrev shift := CategoryTheory.shiftFunctor (CochainComplex C ℤ) (1 : ℤ)

variable {X : TopCat.{0}}

/-- The presheaf of actual relative Betti cochains, placed in the same
degree as the corresponding restriction cone. -/
abbrev relativeShiftedPresheafOn (O : Opens X) :=
  RelativeOpenSupport.relativeCochainPresheaf coeff X (O : Set X) ⋙ extend ⋙ shift

/-- The presheaf of sections of the actual supported singular sheaf complex. -/
abbrev supportedShiftedPresheafOn (O : Opens X) :=
  RelativeSupportedNaturality.supportedSingularSectionPresheaf coeff X O ⋙ extend ⋙ shift

/-- The restriction-cone comparison of relative cochains commutes
with every restriction of the ambient neighborhood. -/
def relativeToSingularConeOn (O : Opens X) :
    relativeShiftedPresheafOn O ⟶
      openPairConePresheaf ((Opens.toTopCat X).op ⋙ Functor.singularCochainsFunctor coeff) O where
  app U := shiftedLiftShortComplex (nativeTopologicalRelativeSequence (unop U) O)
  naturality _ _ i :=
    shiftedLiftShortComplex_naturality
      ((extend.mapShortComplex).map
        (RelativeOpenKernel.relativeOpenCochainSequenceRestriction X coeff O i.unop))

theorem relativeToSingularConeOn_quasiIso (U O : Opens X) :
    QuasiIso ((relativeToSingularConeOn O).app (op U)) :=
  quasiIso_shiftedLiftShortComplex _ (nativeTopologicalRelativeSequence_shortExact U O)

/-- The same relative cochain presheaf maps to sections of the
native singular sheaf complex with support in the closed complement. -/
def relativeToSupportedSectionsOn (O : Opens X) :
    relativeShiftedPresheafOn O ⟶ supportedShiftedPresheafOn O :=
  Functor.whiskerRight (RelativeSupportedNaturality.relativeToSupportedSheafPresheafMap
    coeff X O) (extend ⋙ shift)

theorem relativeToSupportedSectionsOn_quasiIso [MetrizableSpace X] (U O : Opens X) :
    QuasiIso ((relativeToSupportedSectionsOn O).app (op U)) := by
  let f := SupportedRelativeMap.relativeToSupportedSheafSections coeff X O U
  let : QuasiIso f :=
    SupportedRelativeComparison.quasiIso_relativeToSupportedSheafSections_of_metrizable ℂ X O U
  change QuasiIso ((HomologicalComplex.extendMap f ComplexShape.embeddingUpNat)⟦(1 : ℤ)⟧')
  infer_instance

variable {E : Type} [NormedAddCommGroup E]

abbrev relativeShiftedPresheaf (O : Opens E) :=
  relativeShiftedPresheafOn (X := TopCat.of E) O

abbrev supportedShiftedPresheaf (O : Opens E) :=
  supportedShiftedPresheafOn (X := TopCat.of E) O

abbrev relativeToSingularCone (O : Opens E) := relativeToSingularConeOn (X := TopCat.of E) O

theorem relativeToSingularCone_quasiIso (U O : Opens E) :
    QuasiIso ((relativeToSingularCone O).app (op U)) :=
  relativeToSingularConeOn_quasiIso (X := TopCat.of E) U O

abbrev relativeToSupportedSections (O : Opens E) := relativeToSupportedSectionsOn (X := TopCat.of E) O

theorem relativeToSupportedSections_quasiIso (U O : Opens E) :
    QuasiIso ((relativeToSupportedSections O).app (op U)) :=
  relativeToSupportedSectionsOn_quasiIso (X := TopCat.of E) U O

#print axioms relativeToSingularCone_quasiIso
#print axioms relativeToSupportedSections_quasiIso

end
end MumfordUpstream.RelativeOpenDeRhamCone
