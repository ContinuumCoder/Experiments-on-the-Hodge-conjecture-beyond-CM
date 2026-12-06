import MumfordUpstream.ComplexOpenResolutionAugmentation

/-! Equality of the ambient and intrinsic maps in the derived category,
and its consequence for the cohomology of sections on the open. -/

namespace MumfordUpstream.ComplexOpenSingularBetti

open CategoryTheory TopologicalSpace HomologicalComplex
open MumfordUpstream.ComplexSingularSupportDerived MumfordUpstream.ComplexSupportInjective
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
local instance complexOpenComparisonDerived (X : TopCat.{0}) : HasDerivedCategory (A X) :=
  HasDerivedCategory.standard _
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev E (X : TopCat.{0}) (U : Opens X) := supportEvaluation X U
local instance complexOpenComparisonEvalAdd (X : TopCat.{0}) (U : Opens X) : (E X U).Additive :=
  ⟨by intros; rfl⟩
private abbrev U₀ {X : TopCat.{0}} (U : Opens X) := (Opens.toTopCat X).obj U
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) := complexSupportPushforward f
local instance complexOpenComparisonPushAdd {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive :=
  complexSupportPushforward_additive f
private abbrev j := complexConstantInjectiveComplex
private abbrev k := complexSingularAbsoluteNatComplex
private abbrev e := ComplexShape.embeddingUpNat
private abbrev aug := complexSingularAugmentation

private theorem plusMapsEq_of_precompose {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    {S K L : CochainComplex.Plus C} (a : S ⟶ K) (f g : K ⟶ L)
    [IsIso ((DerivedCategory.Plus.Q (C := C)).map a)]
    (h : a.hom ≫ f.hom = a.hom ≫ g.hom) :
    (DerivedCategory.Plus.Q (C := C)).map f = (DerivedCategory.Plus.Q (C := C)).map g := by
  let F := DerivedCategory.Plus.Q (C := C)
  have h₀ : a ≫ f = a ≫ g := (CochainComplex.Plus.ι C).map_injective h
  have h₁ := congrArg F.map h₀
  rw [F.map_comp,F.map_comp] at h₁
  exact (cancel_epi (F.map a)).mp h₁

private theorem independentOpenComparison_derived (X : TopCat.{0}) [StronglyLocallyContractibleSpace X]
    (U : Opens X) [StronglyLocallyContractibleSpace (U₀ U)] :
    (Q X).map (ambientToOpenPlus X U) = (Q X).map (intrinsicToOpenPlus X U) := by
  let f := ambientToOpenPlus X U
  let g := intrinsicToOpenPlus X U
  have ha : (aug X).hom ≫ f.hom = (aug X).hom ≫ g.hom := by
    dsimp only [f,g]
    rw [ambientToOpenPlus_hom,intrinsicToOpenPlus_hom]
    exact independentOpenComparison_augments X U
  letI : IsIso ((Q X).map (aug X)) := complexSingularAugmentation_isIso X
  exact plusMapsEq_of_precompose (aug X) f g ha

#print axioms independentOpenComparison_derived

/-- The ambient-to-open and independent comparison induce the same
cohomology map after taking sections on the actual complement. -/
theorem independentOpenComparison_onSections (X : TopCat.{0}) [MetrizableSpace X]
    [StronglyLocallyContractibleSpace X] (U : Opens X) [StronglyLocallyContractibleSpace (U₀ U)] (n : ℤ) :
    homologyMap (((E X U).mapHomologicalComplex (.up ℤ)).map
      (complexSingularToInjective X ≫ complexAmbientInjectiveRestriction X U ≫
        ambientRestrictionDirectImageComparison X U)) n =
    homologyMap (((E X U).mapHomologicalComplex (.up ℤ)).map (singularToIndependentOpen X U)) n := by
  let K := complexSingularAbsoluteComplex X
  let L := directImageOpenInjectiveComplex X U
  let f := ambientToOpenPlus X U
  let g := intrinsicToOpenPlus X U
  let : K.obj.IsStrictlyGE 0 := by
    change CochainComplex.IsStrictlyGE ((k X).extend e) 0
    infer_instance
  let : L.obj.IsStrictlyGE 0 := by
    change CochainComplex.IsStrictlyGE (((P U.inclusion').mapHomologicalComplex (.up ℤ)).obj (j (U₀ U))) 0
    infer_instance
  have h := openSectionMap_eq U f g (independentOpenComparison_derived X U)
    (absoluteAdditiveSingularComplex_isFlasque X ℂ) (directImageOpenInjectiveComplex_flasque X U) n
  simpa only [f,g,ambientToOpenPlus_hom,intrinsicToOpenPlus_hom] using h

#print axioms independentOpenComparison_onSections

end
end MumfordUpstream.ComplexOpenSingularBetti
