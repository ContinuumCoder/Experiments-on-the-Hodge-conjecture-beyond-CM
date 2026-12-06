import MumfordUpstream.LocallyConstantAbsoluteTarget
import MumfordUpstream.DerivedCoefficientGlobalReadout
import MumfordUpstream.SingularResolutionGlobalSections
import MumfordUpstream.ComplexSheafUnderlyingHypercohomology
import MumfordUpstream.CurveFiberStalk
import MumfordUpstream.AmbientBettiComparison

/-! Absolute Betti readouts in their native linear coefficient models,
with the standard changes of degree-zero coefficient and sections functor. -/

namespace MumfordUpstream.AbsoluteLocallyConstantModel

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves
open Mumford.ConstantModuleAcyclic Mumford.CurveFiberStalk
open MumfordUpstream MumfordUpstream.DerivedCoefficientGlobalReadout
open MumfordUpstream.LocallyConstantAbsoluteTarget MumfordUpstream.SingularResolutionGlobalSections
open OAI.AlgebraicGeometry.Comparison.Betti.ConstantSheafSections
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicTopology.Sheaf

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
private abbrev HQ := ModuleCat.{0} ℚ
private abbrev HC := ModuleCat.{0} ℂ
private abbrev Γ₀ (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) Ab
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev CΓ (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) HC
private abbrev W (X : TopCat.{0}) := X.Sheaf HC
private abbrev UQ : HQ ⥤ Ab := forget₂ _ _
private abbrev UC : HC ⥤ Ab := forget₂ _ _
private abbrev e := ComplexShape.embeddingUpNat

local instance (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : HasDerivedCategory (W X) := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance : HasDerivedCategory HQ := HasDerivedCategory.standard _
local instance : HasDerivedCategory HC := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (Γ₀ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Ab).right_adjoint_additive
local instance (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩
local instance (X : TopCat.{0}) : (CΓ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) HC).right_adjoint_additive
local instance rationalΓAdditive (X : TopCat.{0}) : (rationalGlobalSections X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) HQ).right_adjoint_additive
local instance rationalForgetInjective (X : TopCat.{0}) : (rationalSheafForget X).PreservesInjectiveObjects :=
  rationalSheafForget_preservesInjectives X

private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor Ab n
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev one {C : Type*} [Category C] [Abelian C] (L : C) : CochainComplex.Plus C :=
  ⟨(CochainComplex.singleFunctor C 0).obj L,⟨0,inferInstance⟩⟩
private abbrev extOne {C : Type*} [Category C] [Abelian C] (L : C) : CochainComplex.Plus C :=
  ⟨((CochainComplex.single₀ C).obj L).extend e,⟨0,inferInstance⟩⟩

def singleCoefficientAdapter {C A : Type*} [Category C] [Category A] [Abelian C] [Abelian A]
    (U : C ⥤ A) [U.Additive] {L M : C} (p : L ≅ M) :
    U.mapCochainComplexPlus.obj (one L) ≅ extOne (U.obj M) :=
  (CochainComplex.Plus.fullyFaithfulι A).preimageIso
    ((singleMapHomologicalComplex U (.up ℤ) 0).app L ≪≫
      (CochainComplex.singleFunctor A 0).mapIso (U.mapIso p) ≪≫
      (extendSingleIso e (U.obj M) 0 0 rfl).symm)

def globalSectionsTopIso (X : TopCat.{0}) : Γ₀ X ≅ Γ X :=
  Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology X) Ab
    (isTerminalTop : IsTerminal (⊤ : Opens X))

abbrev complexAbsoluteCoefficient (X : TopCat.{0}) := standardConstantSheaf X
abbrev complexAbsoluteLocallyConstantIso (X : TopCat.{0}) [StronglyLocallyContractibleSpace X] :=
  OAI.Analysis.DifferentialForms.Manifold.DeRhamResolution.constantComplexLocallyConstantIsoOn X

def complexAbsoluteFromNative (X : TopCat.{0}) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X] (n : ℕ) :=
  let L := one (complexAbsoluteCoefficient X)
  let s := singleCoefficientAdapter (complexSheafUnderlying X) (complexAbsoluteLocallyConstantIso X)
  UC.mapIso (singularGlobalComparison (T := X) n).symm ≪≫
    complexUnderlyingHypercohomologyIso X L n ≪≫
    (H n).mapIso ((Γ₀ X).rightDerivedFunctorPlus.mapIso ((Q X).mapIso s)) ≪≫
    (H n).mapIso ((rightDerivedNatIso (globalSectionsTopIso X)).app _)

def rationalCoefficientsGlobalIso (X : TopCat.{0}) :
    rationalGlobalSections X ⋙ UQ ≅ rationalSheafForget X ⋙ Γ X :=
  Functor.isoWhiskerRight (rationalGlobalSections_topIso X) UQ ≪≫ Iso.refl _

def rationalAbsoluteFromNative {X Y : TopCat.{0}} (f : X ⟶ Y) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (I : InjectiveResolution (constantRationalSheaf X)) (n : ℕ) :=
  let L := one (constantRationalSheaf X)
  let s := singleCoefficientAdapter (rationalSheafForget X) (constantModuleIso X (ModuleCat.of ℚ ℚ))
  UQ.mapIso (totalBettiSheafIso f I n) ≪≫
    exactGlobalReadout (rationalSheafForget X) (rationalGlobalSections X) (Γ X) UQ
      (rationalCoefficientsGlobalIso X) L n ≪≫
    (H n).mapIso ((Γ X).rightDerivedFunctorPlus.mapIso ((Q X).mapIso s))

theorem complexExactGlobalReadout_eq (X : TopCat.{0}) (L : CochainComplex.Plus (W X)) (n : ℤ) :
    exactGlobalReadout (complexSheafUnderlying X) (CΓ X) (Γ₀ X) UC (forgetSectionsIso X) L n =
      complexUnderlyingHypercohomologyIso X L n := rfl

#print axioms complexAbsoluteFromNative
#print axioms rationalAbsoluteFromNative
#print axioms complexExactGlobalReadout_eq

end
end MumfordUpstream.AbsoluteLocallyConstantModel
