import MumfordUpstream.CubicPoleRelativeBetti

/-! # Relative Betti classes of the actual global double-pole forms -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local instance : HasDerivedCategory.{1} AmbientComplexSheaves := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} (ModuleCat.{0} ℂ) := HasDerivedCategory.standard _
local instance : ambientGlobalSections.IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology CompactAmbient) (ModuleCat.{0} ℂ)).isRightAdjoint
local instance : ambientGlobalSections.Additive := Functor.additive_of_preserves_binary_products _

/-- The map from actual global constrained double poles to relative Betti cohomology. -/
def ambientGlobalDoublePoleToRelativeBetti : ambientGlobalSections.obj ambientDoublePoleFiveForms ⟶
    relativeSingularCohomology (ModuleCat.of ℂ ℂ) ambientTop (ambientComplement : Set ambientTop) 6 := by
  let F : AmbientComplexSheaves ⥤ ModuleCat.{0} ℂ := ambientGlobalSections
  letI : F.Additive := Functor.additive_of_preserves_binary_products _
  exact Mumford.TwoTermHypercohomology.lastTermGlobalSectionsMap F ambientPoleDifferential 5 ≫
    ambientPoleToRelativeBetti

#print axioms ambientGlobalDoublePoleToRelativeBetti

end

end MumfordUpstream.CubicAmbientTopology
