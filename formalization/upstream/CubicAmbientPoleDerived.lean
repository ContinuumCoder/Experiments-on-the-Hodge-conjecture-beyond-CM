import MumfordUpstream.CubicAmbientPoleInclusion

/-! # The induced map on degree-five hypercohomology -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false

local instance : HasDerivedCategory.{1} AmbientComplexSheaves := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} (ModuleCat.{0} ℂ) := HasDerivedCategory.standard _
local instance : ambientGlobalSections.IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology CompactAmbient) (ModuleCat.{0} ℂ)).isRightAdjoint
local instance : ambientGlobalSections.Additive := Functor.additive_of_preserves_binary_products _

theorem ambientComplementDeRhamOnAmbient_nonnegative : ambientComplementDeRhamOnAmbient.IsStrictlyGE 0 := by
  apply (CochainComplex.isStrictlyGE_iff _ 0).mpr
  intro n hn
  change IsZero ((ambientComplementDeRhamOnAmbientNat.extend (ComplexShape.embeddingUpIntGE 0)).X n)
  apply ambientComplementDeRhamOnAmbientNat.isZero_extend_X
  intro i hi
  have hi' : (i : ℤ) = n := by simpa [ComplexShape.embeddingUpIntGE] using hi
  omega

def ambientComplementDeRhamOnAmbientPlus : CochainComplex.Plus AmbientComplexSheaves :=
  ⟨ambientComplementDeRhamOnAmbient, 0, ambientComplementDeRhamOnAmbient_nonnegative⟩

abbrev ambientHypercohomology (n : ℤ) : CochainComplex.Plus AmbientComplexSheaves ⥤ ModuleCat.{0} ℂ :=
  DerivedCategory.Plus.Q ⋙ ambientGlobalSections.rightDerivedFunctorPlus ⋙
    DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℂ) n

/-- The actual inclusion of pole complexes induces a map of derived sections. -/
def ambientPoleHypercohomologyMap : (ambientHypercohomology 5).obj ambientPoleComplex ⟶
    (ambientHypercohomology 5).obj ambientComplementDeRhamOnAmbientPlus :=
  (ambientHypercohomology 5).map ((CochainComplex.Plus.fullyFaithfulι AmbientComplexSheaves).preimage
    ambientPoleComplexInclusion)

#print axioms ambientPoleHypercohomologyMap

end

end MumfordUpstream.CubicAmbientTopology
