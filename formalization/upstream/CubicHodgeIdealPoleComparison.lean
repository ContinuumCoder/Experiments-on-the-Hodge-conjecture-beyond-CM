import MumfordUpstream.CubicFilteredPolePresheaf
import MumfordUpstream.CubicComplementBetti
import Mumford.TwoTermFilteredFactor

/-! Applying the local Hodge-ideal conditions to the two available de Rham
degrees gives a factorization through the native constrained pole complex. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicTopology.Cohomology.Singular
open Mumford.TwoTermHypercohomology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

private abbrev Z := witnessInclusion '' MumfordUpstream.CubicProjectiveTopology.compactWitnessPoints

private theorem finiteZ : Z.Finite :=
  ((finite_singleton MumfordUpstream.CubicProjectiveTopology.compactWitnessPoint1).insert
    MumfordUpstream.CubicProjectiveTopology.compactWitnessPoint0).image witnessInclusion

/-- Analytic realizations of the two filtered terms, with the conditions
on their actual germs supplied by the local Hodge-ideal calculation. -/
structure WitnessHodgeIdealTerms where
  four : AmbientFormPresheaves
  five : AmbientFormPresheaves
  d : four ⟶ five
  inclFour : four ⟶ ambientComplementFormPresheaf 4
  inclFive : five ⟶ ambientComplementFormPresheaf 5
  exteriorCompatibility : inclFour ≫ ambientComplementPresheafDeRham.d 4 5 = d ≫ inclFive
  fourGerms : ∀ (W : (Opens CompactAmbient)ᵒᵖ) (x : four.obj W),
    PoleNumeratorGermTest 4 1 ∅ W.unop (inclFour.app W x)
  fiveGerms : ∀ (W : (Opens CompactAmbient)ᵒᵖ) (x : five.obj W),
    PoleNumeratorGermTest 5 2 Z W.unop (inclFive.app W x)

namespace WitnessHodgeIdealTerms

variable (A : WitnessHodgeIdealTerms)

def toNativeFour : ambientSheafify.obj A.four ⟶ ambientSimplePoleFourForms :=
  ambientSheafify.map (germTestedPoleFactor finite_empty A.inclFour A.fourGerms)

def toNativeFive : ambientSheafify.obj A.five ⟶ ambientDoublePoleFiveForms :=
  ambientSheafify.map (germTestedPoleFactor finiteZ A.inclFive A.fiveGerms)

theorem toNative_square :
    A.toNativeFour ≫ ambientPoleDifferential = ambientSheafify.map A.d ≫ A.toNativeFive := by
  simp only [toNativeFour, toNativeFive, ambientPoleDifferential, ← Functor.map_comp]
  exact congrArg ambientSheafify.map
    (germTestedPoleFactor_differential A.d A.inclFour A.inclFive A.fourGerms A.fiveGerms A.exteriorCompatibility)

def filteredComplex : CochainComplex.Plus AmbientComplexSheaves := twoTerm (ambientSheafify.map A.d) 5

/-- The two-term complex with analytic Hodge-ideal coefficients maps to
the native two-term complex. -/
def toNativeComplex : A.filteredComplex ⟶ ambientPoleComplex :=
  mapTwoTermFiltered A.toNativeFour A.toNativeFive A.toNative_square 5

private def nativeFourInclusion : ambientSimplePoleFourForms ⟶ ambientComplementDeRhamOnAmbient.X 4 :=
  ambientSheafify.map (ambientPoleFormsInclusion 4 1 ∅) ≫ (extendXAt 4).inv

private def nativeFiveInclusion : ambientDoublePoleFiveForms ⟶ ambientComplementDeRhamOnAmbient.X 5 :=
  ambientSheafify.map (ambientPoleFormsInclusion 5 2 Z) ≫ (extendXAt 5).inv

def fourToComplement : ambientSheafify.obj A.four ⟶ ambientComplementDeRhamOnAmbient.X 4 :=
  ambientSheafify.map A.inclFour ≫ (extendXAt 4).inv

def fiveToComplement : ambientSheafify.obj A.five ⟶ ambientComplementDeRhamOnAmbient.X 5 :=
  ambientSheafify.map A.inclFive ≫ (extendXAt 5).inv

theorem toNativeFour_complement :
    A.toNativeFour ≫ nativeFourInclusion = A.fourToComplement := by
  simp only [toNativeFour, nativeFourInclusion, fourToComplement, ← Category.assoc, ← Functor.map_comp,
    germTestedPoleFactor_inclusion]

theorem toNativeFive_complement :
    A.toNativeFive ≫ nativeFiveInclusion = A.fiveToComplement := by
  simp only [toNativeFive, nativeFiveInclusion, fiveToComplement, ← Category.assoc, ← Functor.map_comp,
    germTestedPoleFactor_inclusion]

theorem exteriorDerivativeOnComplement :
    A.fourToComplement ≫ ambientComplementDeRhamOnAmbient.d 4 5 =
      ambientSheafify.map A.d ≫ A.fiveToComplement := by
  rw [← A.toNativeFour_complement, ← A.toNativeFive_complement]
  rw [Category.assoc, show nativeFourInclusion ≫ ambientComplementDeRhamOnAmbient.d 4 5 =
      ambientPoleDifferential ≫ nativeFiveInclusion from ambientPoleDifferential_square,
    ← Category.assoc, A.toNative_square, Category.assoc]

/-- The actual realization of the analytic Hodge-ideal terms inside the
holomorphic complex on the complement. -/
def filteredInclusion : A.filteredComplex.obj ⟶ ambientComplementDeRhamOnAmbient :=
  toCochainComplex (ambientSheafify.map A.d) 5 ambientComplementDeRhamOnAmbient
    A.fourToComplement A.fiveToComplement A.exteriorDerivativeOnComplement
    (ambientComplementDeRham_six_isZero.eq_zero_of_tgt _)

theorem filteredInclusion_factors :
    filteredInclusion A =
      (CochainComplex.Plus.ι AmbientComplexSheaves).map A.toNativeComplex ≫ ambientPoleComplexInclusion := by
  change _ = (CochainComplex.Plus.ι AmbientComplexSheaves).map
    (mapTwoTermFiltered A.toNativeFour A.toNativeFive A.toNative_square 5) ≫
      toCochainComplex ambientPoleDifferential 5 ambientComplementDeRhamOnAmbient
        nativeFourInclusion nativeFiveInclusion ambientPoleDifferential_square
        (ambientComplementDeRham_six_isZero.eq_zero_of_tgt _)
  rw [mapTwoTermFiltered_toCochainComplex]
  simp only [filteredInclusion, A.toNativeFour_complement, A.toNativeFive_complement]

private abbrev Compl := (Opens.toTopCat ambientTop).obj ambientComplement
private abbrev RCompl := TopCat.Sheaf (ModuleCat.{0} ℂ) Compl
private abbrev jStar := complementPushforwardSheaf

local instance : HasDerivedCategory.{1} AmbientComplexSheaves := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} RCompl := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} (ModuleCat.{0} ℂ) := HasDerivedCategory.standard _
local instance : ambientGlobalSections.IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology CompactAmbient) (ModuleCat.{0} ℂ)).isRightAdjoint
local instance : ambientGlobalSections.Additive := Functor.additive_of_preserves_binary_products _
local instance : jStar.Additive where map_add := by intros; rfl

private def fromAmbientToDirectImage {K : CochainComplex.Plus AmbientComplexSheaves}
    (f : K.obj ⟶ ambientComplementDeRhamOnAmbient) :
    K ⟶ jStar.mapCochainComplexPlus.obj complementHolomorphicComplexPlus :=
  (CochainComplex.Plus.fullyFaithfulι AmbientComplexSheaves).preimage
    (f ≫ ambientComplementDirectImageIso.hom)

private def fromAmbientToDerivedDirectImage {K : CochainComplex.Plus AmbientComplexSheaves}
    (f : K.obj ⟶ ambientComplementDeRhamOnAmbient) :
    DerivedCategory.Plus.Q.obj K ⟶
      jStar.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj complementHolomorphicComplexPlus) :=
  DerivedCategory.Plus.Q.map (fromAmbientToDirectImage f) ≫
    jStar.rightDerivedFunctorPlusUnit.app complementHolomorphicComplexPlus

private theorem fromAmbientToDerivedDirectImage_factor {K L : CochainComplex.Plus AmbientComplexSheaves}
    (i : K ⟶ L) (f : L.obj ⟶ ambientComplementDeRhamOnAmbient) :
    fromAmbientToDerivedDirectImage ((CochainComplex.Plus.ι AmbientComplexSheaves).map i ≫ f) =
      DerivedCategory.Plus.Q.map i ≫ fromAmbientToDerivedDirectImage f := by
  have h₀ : fromAmbientToDirectImage ((CochainComplex.Plus.ι AmbientComplexSheaves).map i ≫ f) =
      i ≫ fromAmbientToDirectImage f := by
    apply (CochainComplex.Plus.ι AmbientComplexSheaves).map_injective
    simp only [fromAmbientToDirectImage, Functor.map_comp,
      Functor.FullyFaithful.map_preimage, Category.assoc]
  simp only [fromAmbientToDerivedDirectImage, h₀, Functor.map_comp, Category.assoc]

/-- The analytic Hodge-ideal complex maps to actual Betti cohomology by
its own holomorphic realization and the derived direct image. -/
def filteredBettiMap :
    (ambientHypercohomology 5).obj A.filteredComplex ⟶
      Basic.singularCohomology (ModuleCat.of ℂ ℂ) Compl 5 :=
  (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℂ) 5).map
    (ambientGlobalSections.rightDerivedFunctorPlus.map
      (fromAmbientToDerivedDirectImage A.filteredInclusion) ≫
      (derivedComplementSectionsIso.app (DerivedCategory.Plus.Q.obj complementHolomorphicComplexPlus)).hom) ≫
    (complementHolomorphicBettiIso 5).hom

theorem filteredBettiMap_factors :
    A.filteredBettiMap =
      (ambientHypercohomology 5).map A.toNativeComplex ≫ ambientPoleToComplementBetti := by
  unfold filteredBettiMap
  rw [A.filteredInclusion_factors, fromAmbientToDerivedDirectImage_factor]
  change _ = _ ≫
    (DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℂ) 5).map
      (ambientGlobalSections.rightDerivedFunctorPlus.map
        (fromAmbientToDerivedDirectImage ambientPoleComplexInclusion) ≫
        (derivedComplementSectionsIso.app (DerivedCategory.Plus.Q.obj complementHolomorphicComplexPlus)).hom) ≫
      (complementHolomorphicBettiIso 5).hom
  simp only [Functor.map_comp, Category.assoc, Functor.comp_map]

/-- Any Hodge filtration classes represented by the analytic Hodge-ideal
complex are represented by the actual constrained global pole complex. -/
theorem filteredBettiRange_le_native :
    A.filteredBettiMap.hom.range ≤ ambientPoleToComplementBetti.hom.range := by
  rw [A.filteredBettiMap_factors]
  rintro _ ⟨x,rfl⟩
  exact ⟨(ambientHypercohomology 5).map A.toNativeComplex x,rfl⟩

end WitnessHodgeIdealTerms

#print axioms WitnessHodgeIdealTerms.filteredInclusion_factors
#print axioms WitnessHodgeIdealTerms.filteredBettiRange_le_native

end
end MumfordUpstream.CubicAmbientTopology

