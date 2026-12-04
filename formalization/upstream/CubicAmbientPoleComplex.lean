import MumfordUpstream.CubicAmbientPoleSheaf
import MumfordUpstream.CubicOpenPoleDifferential
import Mumford.TwoTermHypercohomology

/-! # The two-term pole complex on the compact cubic ambient space -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set
open OAI.AlgebraicGeometry.Comparison.Betti

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev ambientSingularSubset :=
  witnessInclusion '' MumfordUpstream.CubicProjectiveTopology.compactWitnessPoints

set_option backward.isDefEq.respectTransparency true in
/-- The complement differential preserves the two prescribed pole terms. -/
theorem ambientPoleDifferential_mem (W : Opens CompactAmbient) (form : ambientPoleFormsOnOpen 4 1 ∅ W) :
    Holomorphic.DeRhamComplex.differential AmbientModel (↥(W ⊓ ambientComplement)) 4 form.val ∈
      ambientPoleFormsOnOpen 5 2 ambientSingularSubset W := by
  intro a x hx
  obtain ⟨r⟩ := form.property a x hx
  let numerator := affinePoleDifferentialNumeratorOnOpen a 4 r.domain r.numerator.val
  have hn : numerator ∈ vanishingFormsOnOpen 5 (ambientChartParametrization a ⁻¹' ambientSingularSubset) r.domain := by
    change ∀ y : r.domain, ambientChartParametrization a y.val ∈ ambientSingularSubset →
      Holomorphic.DeRhamComplex.inclusion AmbientModel r.domain 5 numerator y = 0
    exact affinePoleDifferentialNumeratorOnOpen_vanishes_at_actual_singular a 4 r.domain r.numerator.val
  refine ⟨⟨r.domain, r.point_mem, r.le_preimage, ⟨numerator, hn⟩, ?_⟩⟩
  have hd := ambientPoleChartPullback_differential a 4 W r.domain r.le_preimage form.val
  have hr := congrArg (Holomorphic.DeRhamComplex.differential AmbientModel (↥(r.domain ⊓ affineComplement a)) 4)
    r.pullback_eq
  exact hd.symm.trans (hr.trans (differential_affineSimplePoleOnOpen a 4 r.domain r.numerator.val))

/-- The actual exterior derivative as a map of the two local pole presheaves. -/
def ambientPolePresheafDifferential :
    ambientPolePresheaf 4 1 ∅ ⟶ ambientPolePresheaf 5 2 ambientSingularSubset where
  app W := ModuleCat.ofHom (((Holomorphic.DeRhamComplex.differential AmbientModel
    (↥(W.unop ⊓ ambientComplement)) 4).comp (ambientPoleFormsOnOpen 4 1 ∅ W.unop).subtype).codRestrict
      (ambientPoleFormsOnOpen 5 2 ambientSingularSubset W.unop) (ambientPoleDifferential_mem W.unop))
  naturality W V h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro form
    apply Subtype.ext
    exact Holomorphic.HolomorphicPullback.pullback_differential _ _ 4 form.val

/-- Exterior differentiation between the two sheaves on the compact ambient space. -/
def ambientPoleDifferential : ambientSimplePoleFourForms ⟶ ambientDoublePoleFiveForms :=
  (presheafToSheaf (Opens.grothendieckTopology CompactAmbient) (ModuleCat.{0} ℂ)).map ambientPolePresheafDifferential

abbrev AmbientComplexSheaves := TopCat.Sheaf (ModuleCat.{0} ℂ) ambientTop

local instance : HasDerivedCategory.{1} AmbientComplexSheaves := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} (ModuleCat.{0} ℂ) := HasDerivedCategory.standard _

/-- The actual complex with simple poles in degree four and constrained double poles in degree five. -/
def ambientPoleComplex : CochainComplex.Plus AmbientComplexSheaves :=
  Mumford.TwoTermHypercohomology.twoTerm ambientPoleDifferential 5

abbrev ambientGlobalSections : AmbientComplexSheaves ⥤ ModuleCat.{0} ℂ :=
  Sheaf.Γ (Opens.grothendieckTopology CompactAmbient) (ModuleCat.{0} ℂ)

local instance : ambientGlobalSections.IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology CompactAmbient) (ModuleCat.{0} ℂ)).isRightAdjoint

local instance : ambientGlobalSections.Additive := Functor.additive_of_preserves_binary_products _

/-- Once the two low cohomology groups of the simple-pole term vanish, the
actual degree-five hypercohomology is computed by global sections of the double-pole term. -/
def ambientPoleHypercohomologyIso
    (h₀ : IsZero (ambientGlobalSections.obj ambientSimplePoleFourForms))
    (h₁ : IsZero ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℂ) 6).obj
      (ambientGlobalSections.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.Q (C := AmbientComplexSheaves)).obj
        (Mumford.TwoTermHypercohomology.single ambientSimplePoleFourForms 5))))) :
    ambientGlobalSections.obj ambientDoublePoleFiveForms ≅
      (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℂ) 5).obj
        (ambientGlobalSections.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.Q (C := AmbientComplexSheaves)).obj
          ambientPoleComplex)) :=
  Mumford.TwoTermHypercohomology.lastTermGlobalSectionsIso ambientGlobalSections ambientPoleDifferential 5 h₀ h₁

#print axioms ambientPoleDifferential_mem
#print axioms ambientPoleDifferential
#print axioms ambientPoleHypercohomologyIso

end

end MumfordUpstream.CubicAmbientTopology
