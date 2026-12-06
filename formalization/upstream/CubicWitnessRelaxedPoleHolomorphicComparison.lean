import MumfordUpstream.CubicWitnessRelaxedPoleComplementComparison
import MumfordUpstream.CubicWitnessModificationComplementHolomorphic
import MumfordUpstream.AnalytifiedExteriorPullback

/-! The regular readout on the modified complement is the genuine
holomorphic pullback of the original global double pole. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAlgebraicDivisorGlobal
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.AlgebraicExteriorModuleSheaf MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3800000
set_option maxRecDepth 10000

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)

private abbrev X := cubicAmbientOverComplex
private abbrev C := cubicDivisorToAmbient witnessCoefficients
private abbrev hC := cartierIdealModule_isInvertible C
  (CubicAmbientSimplePoleVanishing.globalCubicCartier witnessCoefficients)
private abbrev V := witnessOriginalAlgebraicComplement
private abbrev VOver := Over.mk (V.ι ≫ X.hom)
private abbrev M := witnessCompactModification h₀ h₁ hA hdet D hD
private abbrev π := (M h₀ h₁ hA hdet D hD).toBase
private abbrev Y : Over complexBase := Over.mk (π h₀ h₁ hA hdet D hD ≫ X.hom)
private abbrev W := π h₀ h₁ hA hdet D hD ⁻¹ᵁ V
private abbrev WOver := Over.mk ((W h₀ h₁ hA hdet D hD).ι ≫ (Y h₀ h₁ hA hdet D hD).hom)
private abbrev J := witnessGlobalAlgebraicStrictInclusion h₀ h₁ hA hdet D hD
private abbrev Cartier {T Z : Scheme.{0}} (i : Z ⟶ T) :=
  OAI.AlgebraicGeometry.Divisors.LineBundles.Cartier.IdealBundle.Cycles.HasRegularPrincipalImageIdeals i
private abbrev L := witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD
private abbrev p := witnessPoleComplementProjection h₀ h₁ hA hdet D hD

local instance originalPoleOverIntegral : IsIntegral VOver.left := witnessOriginalComplementOver_integral
local instance originalPoleOverSmooth : Smooth VOver.hom :=
  (congrArg (fun f : cubicAmbientScheme ⟶ complexBase => Smooth (V.ι ≫ f)) cubicAmbient_structure_eq).mpr
    witnessOriginalComplementOver_smooth
local instance modifiedPoleOverIntegral : IsIntegral (WOver h₀ h₁ hA hdet D hD).left :=
  witnessModificationComplementOver_integral h₀ h₁ hA hdet D hD
local instance modifiedPoleOverSmooth : Smooth (WOver h₀ h₁ hA hdet D hD).hom := by
  let : Smooth (Y h₀ h₁ hA hdet D hD).hom := witnessModificationStructure_smooth h₀ h₁ hA hdet D hD
  exact inferInstanceAs (Smooth ((W h₀ h₁ hA hdet D hD).ι ≫ (Y h₀ h₁ hA hdet D hD).hom))

def witnessRelaxedFiveCommonOpenHolomorphic (hJ : Cartier (J h₀ h₁ hA hdet D hD))
    (u : Γ(L h₀ h₁ hA hdet D hD,⊤)) :=
  (AnalytifiedForm.exteriorToHolomorphicModuleSheafMap (WOver h₀ h₁ hA hdet D hD) 5).app ⊤
    ((witnessRelaxedFiveComplementIso h₀ h₁ hA hdet D hD hJ).hom.app ⊤
      ((L h₀ h₁ hA hdet D hD).val.map (homOfLE le_top).op u))

theorem witnessRelaxedFiveCommonOpenHolomorphic_readout (hJ : Cartier (J h₀ h₁ hA hdet D hD))
    (u : Γ(L h₀ h₁ hA hdet D hD,⊤)) :
    (holomorphicExteriorToPushforward (p h₀ h₁ hA hdet D hD) 5).val.app
        (op (Open.AffineIsoEvaluation.analyticOpen VOver ⊤))
        (ordinaryDoublePoleGlobalHolomorphic X C V witnessOriginalAlgebraicComplement_disjoint hC 5
          (witnessRelaxedFiveGlobalToOriginal h₀ h₁ hA hdet D hD hJ u)) =
      witnessRelaxedFiveCommonOpenHolomorphic h₀ h₁ hA hdet D hD hJ u := by
  let Z := WOver h₀ h₁ hA hdet D hD
  let α := (witnessRelaxedFiveComplementIso h₀ h₁ hA hdet D hD hJ).hom.app ⊤
      ((L h₀ h₁ hA hdet D hD).val.map (homOfLE le_top).op u)
  let s := ordinaryDoublePoleGlobalAlgebraic X C V witnessOriginalAlgebraicComplement_disjoint hC 5
    (witnessRelaxedFiveGlobalToOriginal h₀ h₁ hA hdet D hD hJ u)
  have h := exteriorToHolomorphicModuleSheafMap_pullback_section (p h₀ h₁ hA hdet D hD) 5 ⊤ s
  have he : α = (exteriorModuleSheafToPushforward (p h₀ h₁ hA hdet D hD) 5).app ⊤ s :=
    witnessRelaxedFiveComplementAlgebraic_readout h₀ h₁ hA hdet D hD hJ u
  exact h.trans (congrArg ((AnalytifiedForm.exteriorToHolomorphicModuleSheafMap Z 5).app ⊤) he.symm)

#print axioms witnessRelaxedFiveCommonOpenHolomorphic_readout

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
