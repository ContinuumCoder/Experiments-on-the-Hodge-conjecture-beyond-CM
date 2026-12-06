import MumfordUpstream.ComplexSingularSupportDerived
import MumfordUpstream.ComplexLocalizationTriangle
import MumfordUpstream.SingularSupportCoefficientDerived
import MumfordUpstream.DerivedCompositeShift

/-! The global third object of ordinary localization reads the literal
relative complex cochains, with the ordinary degree shift. -/

namespace MumfordUpstream.ComplexSupportInjective

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace
open MumfordUpstream.ComplexSingularSupportDerived
open MumfordUpstream.DerivedCompositeShift
open MumfordUpstream.RelativeSheafRationalComplex
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Sheaf
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

private abbrev B := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf B
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev E := ComplexShape.embeddingUpNat
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev UC : ModuleCat.{0} ℂ ⥤ B := forget₂ _ _

local instance (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory B := HasDerivedCategory.standard _

private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor B n
private abbrev R (X : TopCat.{0}) := (Γ X).rightDerivedFunctorPlus
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev F (X : TopCat.{0}) (U : Opens X) := sheafSectionsSupportedOutside X U

local instance localizationGlobalSupportAdditive (X : TopCat.{0}) (U : Opens X) : (F X U).Additive where
  map_add {K L} f g := by
    apply (cancel_mono (kernel.ι _)).mp
    rw [Preadditive.add_comp]
    simp [F,sheafSectionsSupportedOutside,Preadditive.comp_add]

local instance globalShift (X : TopCat.{0}) : (R X).CommShift ℤ :=
  standardRightDerivedCommShift (Γ X)

variable (X : TopCat.{0}) (U : Opens X)

/-- The positive shift in the localization triangle identifies the
ordinary degree-n boundary with supported degree n+1. -/
def ordinaryLocalizationGlobalShiftIso (n : ℤ) :
    ((R X ⋙ H n).obj (ordinaryLocalizationTriangle X U).obj₃) ≅
      ((R X ⋙ H (1+n)).obj ((Q X).obj (relativeSupportComplex X U))) := by
  let K := (Q X).obj (relativeSupportComplex X U)
  exact (H n).mapIso (((R X).commShiftIso (1 : ℤ)).app K) ≪≫
    (((H 0).shiftIso (1 : ℤ) n (1+n) rfl).app ((R X).obj K))

variable [MetrizableSpace X] [StronglyLocallyContractibleSpace X]

/-- The supported additive singular model is compared to the very same
ambient injective model that defines the localization boundary. -/
def derivedComplexSingularSupportToInjective : derivedSingularSupport ℂ X U ≅
    (Q X).obj (relativeSupportComplex X U) := by
  let K := ((sheafForget X).mapHomologicalComplex (.up ℕ)).obj (SheafResolution.singularSheafComplex X)
  let W : CochainComplex.Plus (A X) := ⟨K.extend E,⟨0,inferInstance⟩⟩
  let Z : CochainComplex.Plus (A X) := ⟨(additiveSingularSupport X U ℂ).extend E,⟨0,inferInstance⟩⟩
  let e : ((F X U).mapCochainComplexPlus.obj W).obj ≅ Z.obj := mapExtendCanonicalIso (F X U) K E
  let M := (F X U).mapCochainComplexPlus.obj W
  let e₀ : M ≅ Z := (CochainComplex.Plus.fullyFaithfulι (A X)).preimageIso
    (show (CochainComplex.Plus.ι (A X)).obj M ≅ (CochainComplex.Plus.ι (A X)).obj Z from e)
  change (Q X).obj Z ≅ _
  exact (Q X).mapIso e₀.symm ≪≫ complexSingularSupportDerivedIso X U

private abbrev V := relativeOpenSubspace (U : Set X) (⊤ : Opens X)

/-- The third object evaluated by derived sections retains the exact
Betti class of the relative cochains on the actual top open. -/
def relativeBettiToOrdinaryLocalizationGlobal (n : ℕ) :
    UC.obj (relativeSingularCohomology C (TopCat.of (⊤ : Opens X)) (V X U) (n+1)) ≅
      ((R X ⋙ H (n : ℤ)).obj (ordinaryLocalizationTriangle X U).obj₃) := by
  let e := ordinaryLocalizationGlobalShiftIso X U (n : ℤ)
  have h : (((n+1 : ℕ) : ℤ)) = 1 + (n : ℤ) := by omega
  exact relativeBettiToDerivedSingularSupport X U ℂ (n+1) ≪≫
    ((R X ⋙ H ((n+1 : ℕ) : ℤ)).mapIso (derivedComplexSingularSupportToInjective X U)) ≪≫
    eqToIso (congrArg (fun d : ℤ => (R X ⋙ H d).obj ((Q X).obj (relativeSupportComplex X U))) h) ≪≫ e.symm

#print axioms ordinaryLocalizationGlobalShiftIso
#print axioms derivedComplexSingularSupportToInjective
#print axioms relativeBettiToOrdinaryLocalizationGlobal

end
end MumfordUpstream.ComplexSupportInjective
