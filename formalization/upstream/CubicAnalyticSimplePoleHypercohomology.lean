import MumfordUpstream.CubicAnalyticSimplePoleCechOne
import MumfordUpstream.CubicAnalyticSimplePoleGlobalSections
import MumfordUpstream.CubicGlobalPoleClass
import MumfordUpstream.ShiftedDerivedSingleCohomology
import MumfordUpstream.DerivedExactCohomologyFunctor
import OAI.AlgebraicGeometry.SheafCohomology.Cech.DerivedGlobalSections
import OAI.AlgebraicGeometry.Comparison.Betti.Complex.SheafCohomology

/-! # Global sections compute the degree-five analytic pole hypercohomology -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Mumford.DeligneIntersectionComplex
open MumfordUpstream.DerivedExactCohomologyFunctor MumfordUpstream.ShiftedDerivedSingleCohomology
open OAI.AlgebraicGeometry.SheafCohomology

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev ModC := ModuleCat.{0} ℂ
private abbrev Ab := AddCommGrpCat.{0}
private abbrev J := Opens.grothendieckTopology CompactAmbient
private abbrev ASh := Sheaf J Ab
private abbrev UC : ModC ⥤ Ab := forget₂ _ _
private abbrev U₁ := Coefficients.Projective.restrictComplexSheaf ambientTop
private abbrev U₂ := IntegerCoefficients.Projective.integerSheafForget ambientTop
private abbrev U : AmbientComplexSheaves ⥤ ASh := U₁ ⋙ U₂
private abbrev G : ASh ⥤ Ab := Sheaf.Γ J Ab
private abbrev F := ambientGlobalSections

local instance : HasDerivedCategory.{1} AmbientComplexSheaves := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} ModC := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} ASh := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} Ab := HasDerivedCategory.standard _
local instance : F.IsRightAdjoint := (constantSheafΓAdj J ModC).isRightAdjoint
local instance : F.Additive := (constantSheafΓAdj J ModC).right_adjoint_additive
local instance : G.Additive := (constantSheafΓAdj J Ab).right_adjoint_additive
local instance : U.Additive := ⟨by intros; rfl⟩
local instance : U₂.IsEquivalence := IntegerCoefficients.Projective.integerSheafForget_isEquivalence ambientTop
local instance : U.PreservesInjectiveObjects := by
  let : U₁.PreservesInjectiveObjects := Coefficients.Projective.restrictComplexSheaf_preservesInjectives ambientTop
  let : U₂.PreservesInjectiveObjects := Functor.preservesInjectiveObjects_of_isEquivalence
  exact Functor.preservesInjectiveObjects_comp U₁ U₂
local instance : PreservesFiniteLimits U := by
  let : PreservesFiniteLimits U₁ := Coefficients.Projective.restrictComplexSheaf_preservesFiniteLimits ambientTop
  change PreservesFiniteLimits (U₁ ⋙ U₂)
  infer_instance
local instance : PreservesFiniteColimits U := by
  let : PreservesFiniteColimits U₁ := Coefficients.Projective.restrictComplexSheaf_preservesFiniteColimits ambientTop
  change PreservesFiniteColimits (U₁ ⋙ U₂)
  infer_instance

private def forgetDerivedAmbientSectionsIso :
    F.rightDerivedFunctorPlus ⋙ UC.rightDerivedFunctorPlus ≅ U.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus := by
  let htop : IsTerminal (⊤ : Opens CompactAmbient) := isTerminalTop
  let eqF := Sheaf.ΓNatIsoSheafSections J ModC htop
  let eqG := Sheaf.ΓNatIsoSheafSections J Ab htop
  let a : F ⋙ UC ≅ U ⋙ G := Functor.isoWhiskerRight eqF UC ≪≫
    Iso.refl _ ≪≫ Functor.isoWhiskerLeft U eqG.symm
  exact (rightDerivedCompositionIsoOfExact F UC).symm ≪≫
    rightDerivedNatIso a ≪≫ rightDerivedCompositionIsoOfPreservesInjectives U G

private def shiftedAmbientSimplePoleH1Comparison :
    UC.obj ((DerivedCategory.Plus.homologyFunctor ModC 6).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor AmbientComplexSheaves 5).obj
        ambientSimplePoleFourForms))) ≅
    (Sheaf.functorH.{0} J 1).obj (ambientPoleAdditiveSheaf 4 1) := by
  let A := ambientSimplePoleFourForms
  let K := (DerivedCategory.Plus.singleFunctor AmbientComplexSheaves 5).obj A
  let T := F.rightDerivedFunctorPlus.obj K
  let H := DerivedCategory.Plus.homologyFunctor Ab 6
  let a := (derivedExactCohomologyNatIso UC 6).app T
  let b := forgetDerivedAmbientSectionsIso.app K
  let c := G.rightDerivedFunctorPlus.mapIso (rightDerivedSingleTransport U (Iso.refl (U.obj A)) 5)
  let d := shiftedSingleDerivedCohomologyIso G (U.obj A) 5 1
  let e : (Sheaf.functorH.{0} J 1).obj (ambientPoleAdditiveSheaf 4 1) ≅ (G.rightDerived 1).obj (U.obj A) :=
    (Cech.Compat.TopCat.Sheaf.H.addEquivRightDerivedGlobalSections
      (X := ambientTop) (ambientPoleAdditiveSheaf 4 1) 1).toAddCommGrpIso
  exact a.symm ≪≫ H.mapIso (b ≪≫ c) ≪≫ d ≪≫ e.symm

theorem ambientSimplePoleShiftedDerivedH1_isZero :
    IsZero ((DerivedCategory.Plus.homologyFunctor ModC 6).obj
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.Q (C := AmbientComplexSheaves)).obj
        (Mumford.TwoTermHypercohomology.single ambientSimplePoleFourForms 5)))) := by
  let X := (DerivedCategory.Plus.homologyFunctor ModC 6).obj
    (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor AmbientComplexSheaves 5).obj
      ambientSimplePoleFourForms))
  have h : IsZero (UC.obj X) := ambientSimplePoleH1_isZero.of_iso shiftedAmbientSimplePoleH1Comparison
  let : Subsingleton X := AddCommGrpCat.subsingleton_of_isZero h
  exact ModuleCat.isZero_of_subsingleton X

/-- Global holomorphic double-pole forms compute the relevant degree-five
hypercohomology on the compact ambient projective bundle. -/
def ambientPoleHypercohomologyIso_of_simplePole_vanishing :
    ambientGlobalSections.obj ambientDoublePoleFiveForms ≅
      (DerivedCategory.Plus.homologyFunctor ModC 5).obj
        (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.Q (C := AmbientComplexSheaves)).obj
           ambientPoleComplex)) :=
  ambientPoleHypercohomologyIso ambientSimplePoleGlobalSections_isZero ambientSimplePoleShiftedDerivedH1_isZero

/-- The global-section comparison has the normalization of the existing
relative Betti map, induced by the inclusion of the last term. -/
theorem ambientGlobalDoublePoleToRelativeBetti_viaPoleHypercohomology :
    ambientGlobalDoublePoleToRelativeBetti =
      ambientPoleHypercohomologyIso_of_simplePole_vanishing.hom ≫ ambientPoleToRelativeBetti := by
  change _ = (Mumford.TwoTermHypercohomology.lastTermGlobalSectionsIso F ambientPoleDifferential 5
    ambientSimplePoleGlobalSections_isZero ambientSimplePoleShiftedDerivedH1_isZero).hom ≫ ambientPoleToRelativeBetti
  rw [Mumford.TwoTermHypercohomology.lastTermGlobalSectionsIso_hom]
  rfl

#print axioms ambientSimplePoleShiftedDerivedH1_isZero
#print axioms ambientPoleHypercohomologyIso_of_simplePole_vanishing
#print axioms ambientGlobalDoublePoleToRelativeBetti_viaPoleHypercohomology

end

end MumfordUpstream.CubicAmbientTopology
