import MumfordUpstream.AlgebraicTruncationAnalyticClass
import MumfordUpstream.SingularResolutionGlobalSections
import OAI.AlgebraicGeometry.Comparison.Betti.Smooth.ReferenceCongruence

/-! The native analytic de Rham comparison applied to an algebraic
truncation gives the original ordinary Betti class. -/

namespace MumfordUpstream.NativeAnalyticBettiCohomology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open MumfordUpstream.AlgebraicTruncationAnalyticClass
open MumfordUpstream.ComplexDerivedGlobalRestriction
open MumfordUpstream.SingularResolutionGlobalSections
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Analytic.De
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.FiltrationExtension
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

variable (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom]
private abbrev T := OAI.AlgebraicGeometry.Betti.Scheme.schemePointSpace X
private abbrev C := ModuleCat.{0} ℂ
private abbrev S := ConstantSheafSections.ComplexSheaves (T X)
private abbrev Γ := sections (T X)

local instance : HasDerivedCategory.{1} C := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} (S X) := HasDerivedCategory.standard _
local instance : (Γ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology (T X)) C).right_adjoint_additive

variable [hMetro : MetrizableSpace (schemeComplexPoints X)] [StronglyLocallyContractibleSpace (T X)]
local instance : MetrizableSpace (T X) := hMetro

private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor C n
private abbrev Q := DerivedCategory.Plus.Q (C := S X)
private abbrev A := ConstantSheafSections.standardConstantSheaf (T X)
private abbrev B (n : ℕ) := Basic.singularCohomology (ModuleCat.of ℂ ℂ) (T X) n

private def analyticAugmentationPlus : singleZero (A X) ⟶ analyticSmoothPlus X :=
  ⟨analyticDeRhamAugmentationInt X⟩

private theorem analyticAugmentationPlus_isIso : IsIso ((Q X).map (analyticAugmentationPlus X)) :=
  Localization.inverts (Q X) (CochainComplex.Plus.quasiIso _) (analyticAugmentationPlus X)
    (analyticDeRhamAugmentationInt_quasiIso X)

/-- Betti realization of the actual analytic smooth de Rham complex. -/
def nativeAnalyticBettiIso (n : ℕ) :
    (H n).obj ((Γ X).rightDerivedFunctorPlus.obj ((Q X).obj (analyticSmoothPlus X))) ≅ B X n := by
  let a := @asIso _ _ _ _ ((Q X).map (analyticAugmentationPlus X)) (analyticAugmentationPlus_isIso X)
  exact (H n).mapIso ((Γ X).rightDerivedFunctorPlus.mapIso a.symm) ≪≫
    singularGlobalComparison (T := T X) n

/-- The Betti class selected by the full ordinary comparison and the class
obtained by evaluating derived smooth global sections have the same value. -/
theorem nativeAnalyticBettiIso_readout (n : ℕ) (b : B X n) :
    (nativeAnalyticBettiIso X n).hom
      ((derivedConstantSectionClass (Γ X) (analyticSmoothPlus X) (n : ℤ)
        (Derived.DerivedSheafBetti.singularDerivedConstantLinearEquiv (T X) n b ≫
          (analyticDeRhamResolutionIso X).hom⟦(n : ℤ)⟧'))
        (constantGlobalUnit (T X) (1 : ℂ))) = b := by
  let a := @asIso _ _ _ _ ((Q X).map (analyticAugmentationPlus X)) (analyticAugmentationPlus_isIso X)
  let F := (Γ X).rightDerivedFunctorPlus
  let r := (singularGlobalComparison (T := T X) n).hom
  have h := derivedConstantSectionClass_natural (Γ X) (analyticAugmentationPlus X) (n : ℤ)
    (Derived.DerivedSheafBetti.singularDerivedConstantLinearEquiv (T X) n b)
  have hAug : (analyticDeRhamResolutionIso X).hom =
      DerivedCategory.Q.map (analyticAugmentationPlus X).hom := rfl
  rw [hAug,h]
  change ((derivedConstantSectionClass (Γ X) (singleZero (A X)) (n : ℤ)
    (Derived.DerivedSheafBetti.singularDerivedConstantLinearEquiv (T X) n b) ≫
    (H n).map (F.map a.hom)) ≫ (H n).map (F.map a.inv) ≫ r)
      (constantGlobalUnit (T X) (1 : ℂ)) = _
  simp only [Category.assoc,← (H n).map_comp_assoc,← F.map_comp,a.hom_inv_id,F.map_id]
  have hId : (H (n : ℤ)).map (𝟙 (F.obj ((Q X).obj (singleZero (A X))))) = 𝟙 _ :=
    (H (n : ℤ)).map_id _
  rw [hId,Category.id_comp]
  exact singularGlobalComparison_readout (T := T X) n b

def nativeAnalyticClassFromTruncation (n r : ℕ) (a : algebraicTruncatedCohomology X n r) :
    (DerivedCategory.singleFunctor (S X) 0).obj (A X) ⟶
      ((DerivedCategory.singleFunctor (S X) 0).obj (A X))⟦(n : ℤ)⟧ :=
  Analytic.De.algebraicToAnalyticCohomologyMap X n (algebraicTruncationClass X n r a)

/-- The algebraic filtration comparison and ordinary global de Rham
evaluation give the same Betti realization of the original class. -/
theorem nativeAnalyticBettiIso_algebraicTruncation (n r : ℕ)
    (a : algebraicTruncatedCohomology X n r) :
    (nativeAnalyticBettiIso X n).hom
      ((derivedConstantSectionClass (Γ X) (analyticSmoothPlus X) (n : ℤ)
        (nativeAnalyticClassFromTruncation X n r a ≫ (analyticDeRhamResolutionIso X).hom⟦(n : ℤ)⟧'))
        (constantGlobalUnit (T X) (1 : ℂ))) =
      Smooth.ReferenceCongruence.bettiDownEquiv X n
        (Algebraic.Map.algebraicDeRhamBettiMap X n (algebraicTruncationClass X n r a)) := by
  let v := nativeAnalyticClassFromTruncation X n r a
  let e := Algebraic.Map.analyticConstantBettiIso X n
  let z := e.hom v
  let w := Smooth.ReferenceCongruence.bettiDownEquiv X n z
  have h : Derived.DerivedSheafBetti.singularDerivedConstantLinearEquiv (T X) n w = v := by
    have hh := e.hom_inv_id_apply v
    exact hh
  change (nativeAnalyticBettiIso X n).hom ((derivedConstantSectionClass (Γ X) (analyticSmoothPlus X) (n : ℤ)
    (v ≫ (analyticDeRhamResolutionIso X).hom⟦(n : ℤ)⟧')) (constantGlobalUnit (T X) (1 : ℂ))) = w
  rw [← h]
  exact nativeAnalyticBettiIso_readout X n w

#print axioms nativeAnalyticBettiIso_readout
#print axioms nativeAnalyticBettiIso_algebraicTruncation

end
end MumfordUpstream.NativeAnalyticBettiCohomology
