import MumfordUpstream.CubicWitnessRelaxedAlgebraicPoleReadout

/-! Analytification of the prescribed double-pole form commutes with
its pullback to the common complement. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAlgebraicDivisorGlobal
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open AlgebraicExteriorModuleSheaf NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

local instance directPoleReadoutMonoidal (X : Scheme.{0}) : MonoidalCategory X.Modules :=
  Monoidal.Scheme.Modules.monoidalCategory X

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (hD : ∀ j i, (D j i).IsHomogeneous 2)
  (hForm : WitnessResidueNormalEquations h₀ h₁ hA hdet D)

private abbrev X := Over.mk compactAmbientSchemeOver.hom
private abbrev V := witnessOriginalAlgebraicComplement
private abbrev U := witnessModificationComplementOver h₀ h₁ hA hdet D hD
private abbrev hJ := witnessStrictCartier_of_normalEquations h₀ h₁ hA hdet D hD hForm
private abbrev C := cubicDivisorToAmbient witnessCoefficients
local instance directPoleReadoutDivisorQuasiCompact : QuasiCompact C :=
  inferInstanceAs (QuasiCompact (cubicDivisorToAmbient witnessCoefficients))
private abbrev hC := cartierIdealModule_isInvertible C
  (CubicAmbientSimplePoleVanishing.globalCubicCartier witnessCoefficients)
private abbrev M := witnessRelaxedDoublePoleModule h₀ h₁ hA hdet D hD
private abbrev p := witnessModificationComplementProjection h₀ h₁ hA hdet D hD

private def algebraicForm (u : Γ(M h₀ h₁ hA hdet D hD,⊤)) :
    Γ(exteriorModuleSheaf (U h₀ h₁ hA hdet D hD) 5,⊤) :=
  (witnessRelaxedFiveNativeAlgebraic h₀ h₁ hA hdet D hD hForm).app ⊤ u

private abbrev originalForm (u : Γ(M h₀ h₁ hA hdet D hD,⊤)) :=
  ordinaryDoublePoleGlobalAlgebraic X C V witnessOriginalAlgebraicComplement_disjoint hC 5
    (witnessRelaxedFiveOriginalNativeSection h₀ h₁ hA hdet D hD (hJ h₀ h₁ hA hdet D hD hForm) u)

/-- Once the original algebraic form is identified, its holomorphic
readout is the actual cocycle in the complement comparison. -/
theorem witnessRelaxedFiveNativeAlgebraic_holomorphicDirect_of_top
    (u : Γ(M h₀ h₁ hA hdet D hD,⊤))
    (h : algebraicForm h₀ h₁ hA hdet D hD hForm u =
      (exteriorModuleSheafToPushforward (p h₀ h₁ hA hdet D hD) 5).app ⊤
        (originalForm h₀ h₁ hA hdet D hD hForm u)) :
    (AnalytifiedForm.exteriorToHolomorphicModuleSheafMap (U h₀ h₁ hA hdet D hD) 5).app ⊤
        (algebraicForm h₀ h₁ hA hdet D hD hForm u) =
      (witnessNativePoleCocycleOnCommonOpen h₀ h₁ hA hdet D hD (hJ h₀ h₁ hA hdet D hD hForm) u).val := by
  let s := originalForm h₀ h₁ hA hdet D hD hForm u
  let p₀ := p h₀ h₁ hA hdet D hD
  let z := (AnalytifiedForm.exteriorToHolomorphicModuleSheafMap (U h₀ h₁ hA hdet D hD) 5).app ⊤
  have hh := congrArg z h
  exact hh.trans ((exteriorToHolomorphicModuleSheafMap_pullback_section p₀ 5 ⊤ s).symm.trans
    (witnessNativePoleCocycleOnCommonOpen_val h₀ h₁ hA hdet D hD (hJ h₀ h₁ hA hdet D hD hForm) u))

#print axioms witnessRelaxedFiveNativeAlgebraic_holomorphicDirect_of_top

set_option linter.defProp false in
/-- The native top coefficient analytifies to the ordinary holomorphic
cocycle of the prescribed double-pole form. -/
def witnessRelaxedFiveNativeAlgebraic_holomorphicDirect (u : Γ(M h₀ h₁ hA hdet D hD,⊤)) :=
  let h₀' := witnessRelaxedFiveNativeAlgebraic_topOriginal h₀ h₁ hA hdet D hD hForm u
  let v := (AnalytifiedForm.exteriorToHolomorphicModuleSheafMap (U h₀ h₁ hA hdet D hD) 5).app ⊤
  let h := congrArg v h₀'
  let g := exteriorToHolomorphicModuleSheafMap_pullback_section (p h₀ h₁ hA hdet D hD) 5 ⊤
    (originalForm h₀ h₁ hA hdet D hD hForm u)
  let k := witnessNativePoleCocycleOnCommonOpen_val h₀ h₁ hA hdet D hD (hJ h₀ h₁ hA hdet D hD hForm) u
  (h.trans g.symm).trans k

#print axioms witnessRelaxedFiveNativeAlgebraic_holomorphicDirect

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
