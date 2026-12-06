import MumfordUpstream.SingularResolutionGlobalSections
import MumfordUpstream.ClosedZariskiHypercohomology
import MumfordUpstream.ComplexSheafUnderlyingHypercohomology
import MumfordUpstream.DerivedCompositeShift
import MumfordUpstream.FieldConstantSheafOrientation
import MumfordUpstream.RelativeBettiDerivedOpenRestriction

/-! Betti readout for the shifted constant sheaf of an actual closed
divisor, computed on the source of the closed embedding. -/

namespace MumfordUpstream.ClosedComplexConstantBetti

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite HomologicalComplex
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.ClosedZariskiHypercohomology MumfordUpstream.DerivedCompositeShift
open MumfordUpstream.SingularResolutionGlobalSections MumfordUpstream.FieldConstantSheafOrientation
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafForget.Flasque
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

private abbrev B := AddCommGrpCat.{0}
private abbrev M := ModuleCat.{0} ℂ
private abbrev UC : M ⥤ B := forget₂ _ _
private abbrev A (X : TopCat.{0}) := X.Sheaf B
private abbrev S (X : TopCat.{0}) := X.Sheaf M
private abbrev Γ₀ (X : TopCat.{0}) := Sheaf.Γ (Opens.grothendieckTopology X) B
private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X

local instance closedComplexConstantAbDerived : HasDerivedCategory B := HasDerivedCategory.standard _
local instance closedComplexConstantModDerived : HasDerivedCategory M := HasDerivedCategory.standard _
local instance closedComplexConstantSheafDerived (X : TopCat.{0}) : HasDerivedCategory (A X) :=
  HasDerivedCategory.standard _
local instance closedComplexConstantFieldDerived (X : TopCat.{0}) : HasDerivedCategory (S X) :=
  HasDerivedCategory.standard _
local instance closedComplexConstantΓ₀Add (X : TopCat.{0}) : (Γ₀ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) B).right_adjoint_additive
local instance closedComplexConstantΓAdd (X : TopCat.{0}) : (Γ X).Additive := ⟨by intros; rfl⟩
local instance closedComplexConstantΓ₀Shift (X : TopCat.{0}) : (Γ₀ X).rightDerivedFunctorPlus.CommShift ℤ :=
  standardRightDerivedCommShift (Γ₀ X)
local instance closedComplexConstantPushAdd {D X : TopCat.{0}} (f : D ⟶ X) :
    (TopCat.Sheaf.pushforward B f).Additive := ⟨by intros; rfl⟩

private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor B n
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev U := complexSheafUnderlying
private abbrev L (X : TopCat.{0}) := fieldConstantSheaf ℂ X
private abbrev c (X : TopCat.{0}) := (U X).obj (L X)
private abbrev P {D X : TopCat.{0}} (f : D ⟶ X) := TopCat.Sheaf.pushforward B f

private abbrev one {C : Type*} [Category C] [Abelian C] (L : C) (n : ℤ) : CochainComplex.Plus C :=
  ⟨(CochainComplex.singleFunctor C n).obj L,⟨n,inferInstance⟩⟩

private def singleCochainImageIso {C E : Type*} [Category C] [Category E] [Abelian C] [Abelian E]
    (P : C ⥤ E) [P.Additive] (L : C) (n : ℤ) :
    P.mapCochainComplexPlus.obj (one L n) ≅ one (P.obj L) n :=
  (CochainComplex.Plus.fullyFaithfulι E).preimageIso ((singleMapHomologicalComplex P (.up ℤ) n).app L)

private def absoluteBettiIso (D : TopCat.{0}) [StronglyLocallyContractibleSpace D] [MetrizableSpace D] (n : ℕ) :
    (H (n : ℤ)).obj ((Γ₀ D).rightDerivedFunctorPlus.obj ((Q D).obj (one (c D) 0))) ≅
      UC.obj (Basic.singularCohomology (ModuleCat.of ℂ ℂ) D n) := by
  let t := singleCochainImageIso (U D) (L D) 0
  let e := complexUnderlyingHypercohomologyIso D (one (L D) 0) (n : ℤ)
  exact (H (n : ℤ)).mapIso ((Γ₀ D).rightDerivedFunctorPlus.mapIso ((Q D).mapIso t.symm)) ≪≫
    e.symm ≪≫ UC.mapIso (singularGlobalComparison (T := D) n)

/-- Read cohomology in degree one plus the ordinary degree, using the
canonical removal of the normal shift on the divisor. -/
def closedComplexConstantBettiIso {D X : TopCat.{0}} [StronglyLocallyContractibleSpace D] [MetrizableSpace D]
    (f : D ⟶ X) (hf : Topology.IsClosedEmbedding f) (n : ℕ) :
    (H (1 + (n : ℤ))).obj ((Γ X).rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor (A X) 1).obj
        ((sheafForget X).obj ((TopCat.Sheaf.pushforward M f).obj (L D))))) ≅
      UC.obj (Basic.singularCohomology (ModuleCat.of ℂ ℂ) D n) := by
  let h := H (1 + (n : ℤ))
  let E := (Γ₀ D).rightDerivedFunctorPlus
  let a : Γ X ≅ Γ₀ X :=
    (Sheaf.ΓNatIsoSheafSections (Opens.grothendieckTopology X) B isTerminalTop).symm
  let t := singleCochainImageIso (P f) (c D) 1
  let e := closedPushforwardHypercohomologyIso f hf (one (c D) 1)
  let s := ((DerivedCategory.Plus.singleFunctors (A D)).shiftIso (-1 : ℤ) 1 0 (by norm_num)).app (c D)
  let v := ((E.commShiftIso (-1 : ℤ)).app ((Q D).obj (one (c D) 0)))
  let j := ((H 0).shiftIso (-1 : ℤ) (1 + (n : ℤ)) (n : ℤ) (by omega)).app
    (E.obj ((Q D).obj (one (c D) 0)))
  exact h.mapIso ((rightDerivedNatIso a).app _ ≪≫
    (Γ₀ X).rightDerivedFunctorPlus.mapIso ((Q X).mapIso t.symm) ≪≫ e ≪≫
    E.mapIso s.symm ≪≫ v) ≪≫ j ≪≫ absoluteBettiIso D n

#print axioms closedComplexConstantBettiIso

end
end MumfordUpstream.ClosedComplexConstantBetti
