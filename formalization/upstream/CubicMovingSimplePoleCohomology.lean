import MumfordUpstream.CubicMovingSimplePoleSheaf
import MumfordUpstream.CubicAnalyticSimplePoleHypercohomology
import MumfordUpstream.CubicMovingNativeSaitoDeRham

/-! Vanishing of the simple-pole term gives global double-pole
representatives in the fourth filtered de Rham complex. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set
open Mumford.CubicPlaneConfiguration Mumford.TwoTermHypercohomology
open MumfordUpstream.ProjectiveHypersurfaceFilteredPoles

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

private abbrev F := ambientGlobalSections
private abbrev Sh := AmbientComplexSheaves
private abbrev C := ModuleCat.{0} ℂ
private abbrev J := Opens.grothendieckTopology CompactAmbient
private abbrev G := presheafToSheaf J C
private abbrev D (q : CubicPlaneParameter) := movingCubicDivisorAtlas q
private abbrev B (q : CubicPlaneParameter) := G.obj (polePresheaf (D q) 4 1 ∅)
private abbrev K (q : CubicPlaneParameter) (h :
    cubicProjectiveJacobianLocus (coefficients q.rows q.2) = movingMarks q) := movingPointIdealPoleTerms q h

local instance : HasDerivedCategory.{1} Sh := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} C := HasDerivedCategory.standard _
local instance : F.IsRightAdjoint := (constantSheafΓAdj J C).isRightAdjoint
local instance : F.Additive := Functor.additive_of_preserves_binary_products _

theorem movingSimplePoleGlobalSections_isZero (q : CubicPlaneParameter) : IsZero (F.obj (B q)) :=
  ambientSimplePoleGlobalSections_isZero.of_iso (F.mapIso (movingSimplePoleSheafIso q)).symm

private def singleIso (n : ℤ) {A B : Sh} (e : A ≅ B) : single A n ≅ single B n :=
  (CochainComplex.Plus.fullyFaithfulι Sh).preimageIso ((CochainComplex.singleFunctor Sh n).mapIso e)

theorem movingSimplePoleShiftedDerivedH1_isZero (q : CubicPlaneParameter) :
    IsZero ((DerivedCategory.Plus.homologyFunctor C 6).obj
      (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj (single (B q) 5)))) :=
  ambientSimplePoleShiftedDerivedH1_isZero.of_iso (((DerivedCategory.Plus.Q ⋙ F.rightDerivedFunctorPlus ⋙
    DerivedCategory.Plus.homologyFunctor C 6).mapIso (singleIso 5 (movingSimplePoleSheafIso q))).symm)

/-- Global sections of the actual moving double-pole term compute
degree-five hypercohomology of the filtered complex. -/
def movingPoleHypercohomologyIso (q : CubicPlaneParameter)
    (h : cubicProjectiveJacobianLocus (coefficients q.rows q.2) = movingMarks q) :
    F.obj (G.obj (polePresheaf (D q) 5 2 (movingMarks q))) ≅
    (DerivedCategory.Plus.homologyFunctor C 5).obj
      (F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj (K q h).complex)) :=
  lastTermGlobalSectionsIso F (G.map (K q h).d) 5
    (movingSimplePoleGlobalSections_isZero q) (movingSimplePoleShiftedDerivedH1_isZero q)

/-- The above comparison is induced by inclusion of the last term. -/
theorem movingPoleHypercohomologyIso_hom (q : CubicPlaneParameter)
    (h : cubicProjectiveJacobianLocus (coefficients q.rows q.2) = movingMarks q) :
    (movingPoleHypercohomologyIso q h).hom = lastTermGlobalSectionsMap F (G.map (K q h).d) 5 := rfl

/-- Every global section of a pole term is a literal complement form
satisfying the chartwise numerator conditions. -/
def movingPoleGlobalSectionsIso (q : CubicPlaneParameter) (p k : ℕ) (S : Set ambientTop) :
    F.obj (G.obj (polePresheaf (D q) p k S)) ≅ ModuleCat.of ℂ (poleSubmodule (D q) p k S ⊤) := by
  let P := polePresheaf (D q) p k S
  letI := isIso_toSheafify J (polePresheaf_isSheaf (D q) p k S)
  exact (Sheaf.ΓNatIsoSheafSections J C (isTerminalTop : IsTerminal (⊤ : Opens ambientTop))).app (G.obj P) ≪≫
    ((asIso (toSheafify J P)).app (op ⊤)).symm

#print axioms movingSimplePoleGlobalSections_isZero
#print axioms movingSimplePoleShiftedDerivedH1_isZero
#print axioms movingPoleHypercohomologyIso
#print axioms movingPoleGlobalSectionsIso

end
end MumfordUpstream.CubicAmbientTopology
