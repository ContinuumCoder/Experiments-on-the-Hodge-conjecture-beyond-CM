import MumfordUpstream.RationalSingularSupportDerivedReadout
import MumfordUpstream.OrdinaryLocalizationGlobalReadout
import MumfordUpstream.RationalRelativeCochainRetraction
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-! The same coefficient inclusion induces a map between the genuine
rational and complex supported injective resolutions. -/

namespace MumfordUpstream.RelativeSheafRationalComplex

open CategoryTheory TopologicalSpace HomologicalComplex
open MumfordUpstream.SupportedInjectiveCohomologyDeck MumfordUpstream.ComplexSupportInjective
open OAI.AlgebraicGeometry.ComplexMultiplication.HodgeComparison.PositiveCohomologyConjugation.CM.Construction
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev C := ModuleCat.of ℂ ℂ
private abbrev UQ : ModuleCat.{0} ℚ ⥤ Ab := forget₂ _ _
private abbrev UC : ModuleCat.{0} ℂ ⥤ Ab := forget₂ _ _
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X

local instance rationalComplexInjectiveSheafDerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance rationalComplexInjectiveAbDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _

private abbrev D (X : TopCat.{0}) (n : ℤ) := (Γ X).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor Ab n
private abbrev P (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev I (X : TopCat.{0}) (O : Opens X) : CochainComplex.Plus (A X) := ⟨supportedInjectiveComplex X O,⟨0,inferInstance⟩⟩
private abbrev V (X : TopCat.{0}) (O : Opens X) := relativeOpenSubspace (O : Set X) (⊤ : Opens X)

variable (X : TopCat.{0}) (O : Opens X) [MetrizableSpace X] [∀ V : Opens X, ParacompactSpace V]
  [StronglyLocallyContractibleSpace X]
  (hX : ContractibleNeighborhoodBasis X)

local instance rationalComplexSupportGlobalAdditive : (Γ X).Additive := ⟨by intros; rfl⟩

/-- The actual cochain change of coefficients in the two supported
injective realizations. -/
def rationalComplexInjectiveSupportChange : (P X).obj (I X O) ⟶ (P X).obj (relativeSupportComplex X O) :=
  (rationalDerivedSingularSupportToInjective X hX O).inv ≫ derivedSingularSupportCoefficient X O ≫
    (derivedComplexSingularSupportToInjective X O).hom

/-- Rational relative Betti readout with the same singular coefficient
comparison used on the complex side. -/
def rationalRelativeBettiToInjective (n : ℕ) :
    UQ.obj (relativeSingularCohomology Q (TopCat.of (⊤ : Opens X)) (V X O) n) ≅ (D X n).obj ((P X).obj (I X O)) :=
  relativeBettiToDerivedSingularSupport X O ℚ n ≪≫ (D X n).mapIso (rationalDerivedSingularSupportToInjective X hX O)

def complexRelativeBettiToInjective (n : ℕ) :
    UC.obj (relativeSingularCohomology C (TopCat.of (⊤ : Opens X)) (V X O) n) ≅
      (D X n).obj ((P X).obj (relativeSupportComplex X O)) :=
  relativeBettiToDerivedSingularSupport X O ℂ n ≪≫ (D X n).mapIso (derivedComplexSingularSupportToInjective X O)

/-- Coefficients change through ordinary relative singular cochains in
both injective models. -/
theorem rationalComplexInjectiveSupportChange_Betti (n : ℕ) :
    (rationalRelativeBettiToInjective X O hX n).hom ≫ (D X n).map (rationalComplexInjectiveSupportChange X O hX) =
      UQ.map (rationalToComplexRelativeCohomology (TopCat.of (⊤ : Opens X)) (V X O) n) ≫
        (complexRelativeBettiToInjective X O n).hom := by
  let G := D X n
  let a := (relativeBettiToDerivedSingularSupport X O ℚ n).hom
  let b := (relativeBettiToDerivedSingularSupport X O ℂ n).hom
  let e := G.mapIso (rationalDerivedSingularSupportToInjective X hX O)
  let f := G.mapIso (derivedComplexSingularSupportToInjective X O)
  let k := G.map (derivedSingularSupportCoefficient X O)
  unfold rationalComplexInjectiveSupportChange
  rw [G.map_comp,G.map_comp]
  change (a ≫ e.hom) ≫ (e.inv ≫ k ≫ f.hom) = _ ≫ (b ≫ f.hom)
  have h : a ≫ k = UQ.map (rationalToComplexRelativeCohomology (TopCat.of (⊤ : Opens X)) (V X O) n) ≫ b :=
    relativeBettiToDerivedSingularSupport_coefficient X O n
  simp only [Category.assoc,e.hom_inv_id_assoc,reassoc_of% h]

#print axioms rationalComplexInjectiveSupportChange_Betti

theorem rationalComplexInjectiveSupportChange_ne_zero (n : ℕ)
    (v : relativeSingularCohomology Q (TopCat.of (⊤ : Opens X)) (V X O) n) (hv : v ≠ 0) :
    rationalComplexInjectiveSupportChange X O hX ≠ 0 := by
  intro h
  have hp := rationalComplexInjectiveSupportChange_Betti X O hX n
  let G := (Γ X).rightDerivedFunctorPlus
  let H := DerivedCategory.Plus.homologyFunctor Ab (n : ℤ)
  let K := I X O
  let L := relativeSupportComplex X O
  let : G.CommShift ℤ := Functor.instCommShiftPlusRightDerivedFunctorPlusInt (Γ X)
  let : G.IsTriangulated := Functor.instIsTriangulatedPlusRightDerivedFunctorPlus (Γ X)
  let : G.PreservesZeroMorphisms := Functor.IsTriangulated.instPreservesZeroMorphisms G
  have hg : G.map (0 : (P X).obj K ⟶ (P X).obj L) = 0 :=
    G.map_zero _ _
  have hzero : (D X n).map (0 : (P X).obj (I X O) ⟶ (P X).obj (relativeSupportComplex X O)) = 0 := by
    change H.map (G.map 0) = 0
    rw [hg,H.map_zero]
  rw [h,hzero,Limits.comp_zero] at hp
  let b := complexRelativeBettiToInjective X O n
  have hz := ConcreteCategory.congr_hom hp v
  change 0 = b.hom (rationalToComplexRelativeCohomology (TopCat.of (⊤ : Opens X)) (V X O) n v) at hz
  have hc : rationalToComplexRelativeCohomology (TopCat.of (⊤ : Opens X)) (V X O) n v = 0 := by
    apply (AddCommGrpCat.mono_iff_injective b.hom).mp inferInstance
    rw [map_zero]
    exact hz.symm
  apply hv
  apply rationalToComplexRelativeCohomology_injective (TopCat.of (⊤ : Opens X)) (V X O) n
  rw [map_zero]
  exact hc

#print axioms rationalComplexInjectiveSupportChange_ne_zero

end
end MumfordUpstream.RelativeSheafRationalComplex
