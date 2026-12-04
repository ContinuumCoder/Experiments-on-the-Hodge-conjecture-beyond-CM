import MumfordUpstream.CdmSmoothProjectiveHypersurface
import MumfordUpstream.CubicHodgeIdealPoleComparison

/-! The filtered de Rham comparison on a closed algebraic pair uses
the map from a chosen filtered sheaf complex into the derived direct
image of the literal holomorphic complex on the complement. -/

namespace MumfordUpstream.FilteredHolomorphicBettiRealization

open CategoryTheory TopologicalSpace HomologicalComplex
open MumfordUpstream.SaitoAlgebraicBettiLocalization
open OAI.AlgebraicGeometry.Comparison.Betti
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

private abbrev C := ModuleCat.{0} ℂ
private abbrev CSh (X : TopCat.{0}) := TopCat.Sheaf C X
private abbrev Γ (X : TopCat.{0}) : CSh X ⥤ C := Sheaf.Γ (Opens.grothendieckTopology X) C

local instance realizationSheafHasDerived (X : TopCat.{0}) :
    HasDerivedCategory.{1} (CSh X) := HasDerivedCategory.standard _
local instance realizationModuleHasDerived : HasDerivedCategory.{1} C :=
  HasDerivedCategory.standard _
local instance realizationGammaAdjoint (X : TopCat.{0}) : (Γ X).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) C).isRightAdjoint
local instance realizationGammaAdditive (X : TopCat.{0}) : (Γ X).Additive :=
  Functor.additive_of_preserves_binary_products _

private abbrev DΓ (X : TopCat.{0}) := (Γ X).rightDerivedFunctorPlus
private abbrev HC (n : ℕ) := DerivedCategory.Plus.homologyFunctor C (n : ℤ)

variable (X : TopCat.{0}) (U : Opens X)
private abbrev T := (Opens.toTopCat X).obj U
private abbrev J := TopCat.Sheaf.pushforward C U.inclusion'

local instance realizationOpenDirectImageAdditive : (J X U).Additive where
  map_add := by intros; rfl

/-- The holomorphic de Rham complex, with its native sheaf differential
and the zero extension to integer cochain degrees. -/
def openHolomorphicDeRham (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E (T X U)] [IsManifold 𝓘(ℂ, E) ∞ (T X U)] :
    CochainComplex.Plus (CSh (T X U)) := by
  let K := Holomorphic.SheafComplex.sheafComplex E (T X U)
  let v := ComplexShape.embeddingUpIntGE 0
  refine ⟨K.extend v, 0, ?_⟩
  apply (CochainComplex.isStrictlyGE_iff _ 0).mpr
  intro n hn
  apply HomologicalComplex.isZero_extend_X
  intro i hi
  have he : (i : ℤ) = n := by simpa [v, ComplexShape.embeddingUpIntGE] using hi
  omega

/-- The chosen sheaf-cohomology and ordinary Betti identifications on
the complement. They refer to the actual holomorphic complex. -/
structure OrdinaryComparison (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E (T X U)] [IsManifold 𝓘(ℂ, E) ∞ (T X U)] where
  derivedSections : (J X U).rightDerivedFunctorPlus ⋙ DΓ X ≅ DΓ (T X U)
  ordinaryBetti (n : ℕ) :
    (HC n).obj ((DΓ (T X U)).obj (DerivedCategory.Plus.Q.obj (openHolomorphicDeRham X U E))) ≅
      complementCohomology X (U : Set X) n

/-- A filtered realization of the holomorphic complex on the
complement at one Hodge level, with the chosen filtered complex on
the ambient space and its map to the termwise direct image. -/
structure FilteredPresentation (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E (T X U)] [IsManifold 𝓘(ℂ, E) ∞ (T X U)] where
  comparison : OrdinaryComparison X U E
  term : CochainComplex.Plus (CSh X)
  inclusion : term ⟶ (J X U).mapCochainComplexPlus.obj (openHolomorphicDeRham X U E)

/-- The Betti map of a chosen filtered term uses the derived direct
image unit followed by the ordinary de Rham comparison. -/
def FilteredPresentation.bettiMap {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E (T X U)] [IsManifold 𝓘(ℂ, E) ∞ (T X U)]
    (F : FilteredPresentation X U E) (n : ℕ) :
    (HC n).obj ((DΓ X).obj (DerivedCategory.Plus.Q.obj F.term)) ⟶
      complementCohomology X (U : Set X) n :=
  (HC n).map ((DΓ X).map (DerivedCategory.Plus.Q.map F.inclusion ≫
    (J X U).rightDerivedFunctorPlusUnit.app (openHolomorphicDeRham X U E)) ≫
    (F.comparison.derivedSections.app (DerivedCategory.Plus.Q.obj (openHolomorphicDeRham X U E))).hom) ≫
    (F.comparison.ordinaryBetti n).hom

/-- A map of filtered representatives commuting with the actual
holomorphic inclusion also commutes with the induced ordinary Betti
map. -/
theorem FilteredPresentation.bettiMap_factor {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E (T X U)] [IsManifold 𝓘(ℂ, E) ∞ (T X U)]
    (A B : FilteredPresentation X U E) (n : ℕ) (f : A.term ⟶ B.term)
    (hComparison : A.comparison = B.comparison) (hForms : f ≫ B.inclusion = A.inclusion) :
    A.bettiMap X U n =
      (DerivedCategory.Plus.Q ⋙ DΓ X ⋙ HC n).map f ≫ B.bettiMap X U n := by
  unfold FilteredPresentation.bettiMap
  rw [hComparison, ← hForms]
  simp only [Functor.map_comp, Functor.comp_map, Category.assoc]

/-- Choose the localized analytic Hodge module's filtered de Rham
presentation on every smooth projective reduced hypersurface pair.
The choice records the sheaf resolution and its comparison maps. -/
def LocalizedHodgeModuleDeRhamReadout : Type 1 :=
  ∀ {X : TopCat.{0}} {U : Opens X} (P : AlgebraicPair X (U : Set X)),
    SmoothProjectiveHypersurface P →
    ∀ (_p : ℤ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      [ChartedSpace E (T X U)] [IsManifold 𝓘(ℂ, E) ∞ (T X U)],
      FilteredPresentation X U E

/-- Deligne's and Saito's filtered de Rham comparison, on the
localized Hodge module and the chosen ordinary comparison.
The filtration on cohomology is the image of the filtered term. -/
def HodgeFilteredDeRhamComparison (L : HodgeFiltrationReadout)
    (D : LocalizedHodgeModuleDeRhamReadout) : Prop :=
  ∀ {X : TopCat.{0}} {U : Opens X} (P : AlgebraicPair X (U : Set X))
    (h : SmoothProjectiveHypersurface P)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E (T X U)] [IsManifold 𝓘(ℂ, E) ∞ (T X U)] (n : ℕ) (p : ℤ),
    L.onComplement P n p = ((@D X U P h p E _ _ _ _).bettiMap X U n).hom.range

open MumfordUpstream.CubicAmbientTopology

private abbrev Compl := (Opens.toTopCat ambientTop).obj ambientComplement
local instance witnessRealizationCharts : ChartedSpace AmbientModel Compl :=
  inferInstanceAs (ChartedSpace AmbientModel (↥ambientComplement))
local instance witnessRealizationManifold : IsManifold 𝓘(ℂ, AmbientModel) ∞ Compl :=
  inferInstanceAs (IsManifold 𝓘(ℂ, AmbientModel) ∞ (↥ambientComplement))

/-- The fixed witness uses the native sheaf-direct-image and
holomorphic-to-ordinary Betti comparisons. -/
def compactWitnessOrdinaryComparison : OrdinaryComparison ambientTop ambientComplement AmbientModel where
  derivedSections := derivedComplementSectionsIso
  ordinaryBetti := complementHolomorphicBettiIso

/-- The filtered witness terms and their differential give a
presentation with the literal ordinary comparison. -/
def compactWitnessFilteredPresentation (A : WitnessHodgeIdealTerms) :
    FilteredPresentation ambientTop ambientComplement AmbientModel where
  comparison := compactWitnessOrdinaryComparison
  term := A.filteredComplex
  inclusion := (CochainComplex.Plus.fullyFaithfulι AmbientComplexSheaves).preimage
    (A.filteredInclusion ≫ ambientComplementDirectImageIso.hom)

theorem compactWitnessFilteredPresentation_bettiMap (A : WitnessHodgeIdealTerms) :
    (compactWitnessFilteredPresentation A).bettiMap ambientTop ambientComplement 5 = A.filteredBettiMap :=
  rfl

#print axioms openHolomorphicDeRham
#print axioms compactWitnessFilteredPresentation_bettiMap

end
end MumfordUpstream.FilteredHolomorphicBettiRealization
