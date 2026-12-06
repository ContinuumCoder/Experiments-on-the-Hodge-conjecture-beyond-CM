import MumfordUpstream.CubicWitnessCommonComplementTopPoints
import MumfordUpstream.CubicWitnessCompactDimension
import MumfordUpstream.CubicWitnessRelaxedBettiClass
import MumfordUpstream.CubicWitnessGlobalOrdinaryPole

/-! The original pole cohomology class is ordinary integration of
its native degree-five holomorphic cocycle on the algebraic open. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory TopologicalSpace HomologicalComplex
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAlgebraicDivisorGlobal CubicAmbientTopology
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open AlgebraicExteriorModuleSheaf
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.CycleClass.Thom.Affine.DimensionBridge.Constructions
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

private abbrev X := compactAmbientSchemeOver
private abbrev V := witnessOriginalAlgebraicComplement
private abbrev U := witnessOriginalComplementOver
private abbrev C := cubicDivisorToAmbient witnessCoefficients
private abbrev hC := cartierIdealModule_isInvertible C
  (CubicAmbientSimplePoleVanishing.globalCubicCartier witnessCoefficients)
private abbrev E := RegularSmoothness.NativeModel U
private abbrev T := ↥(Open.AffineIsoEvaluation.analyticOpen U ⊤)
private abbrev K := Holomorphic.DeRhamComplex.complex E T
private abbrev Q := witnessOriginalNativeDoublePoleModule

local instance nativePoleReadoutIntegral :
    IsIntegral (Over.mk (V.ι ≫ X.hom)).left := witnessOriginalComplementOver_integral
local instance nativePoleReadoutSmooth :
    Smooth (Over.mk (V.ι ≫ X.hom)).hom := witnessOriginalComplementOver_smooth

theorem witnessOriginalComplementModel_finrank : Module.finrank ℂ E = 5 := by
  let : LocallyOfFiniteType U.hom := inferInstanceAs (LocallyOfFiniteType U.hom)
  change Module.finrank ℂ (Fin (OAI.AlgebraicGeometry.Betti.AffineDimension.Realization.functionFieldDifferentialDimension U.hom) → ℂ) = _
  rw [Module.finrank_pi,Fintype.card_fin,← TranscendenceDimension.schemeTranscendenceDimension_eq_functionFieldDifferentialDimension]
  change TranscendenceDimension.schemeTranscendenceDimension (V.ι ≫ X.hom) = _
  have h := OpenFunctionField.schemeTranscendenceDimension_openImmersion V.ι X.hom
  have hA : cubicAmbientToComplex = X.hom := cubicAmbient_structure_eq
  rw [h,← hA]
  exact witnessCompactAmbient_transcendenceDimension

def witnessOriginalNativePoleTopCocycle (t : Γ(Q,⊤)) : Representatives.cochainCocycles K 5 := by
  let e := ordinaryDoublePoleGlobalHolomorphic X C V witnessOriginalAlgebraicComplement_disjoint hC 5 t
  refine ⟨e,(Representatives.mem_cochainCocycles_iff K 5 _).mpr ?_⟩
  rw [Holomorphic.DeRhamComplex.complex_d]
  apply MumfordUpstream.HolomorphicDimensionVanishing.holomorphicForms_eq_zero_of_finrank_lt
  rw [witnessOriginalComplementModel_finrank]
  decide

theorem witnessOriginalNativeGlobalHolomorphic_Betti (t : Γ(Q,⊤)) :
    witnessHolomorphicTopComplementClass (witnessOriginalNativeGlobalHolomorphic t) =
    Functor.singularCohomologyPullback (ModuleCat.of ℂ ℂ)
      (TopCat.ofHom ⟨witnessOriginalComplementTopPoint,witnessOriginalComplementTopPoint_holomorphic.continuous⟩) 5
      (HolomorphicBettiIntegration.holomorphicCohomologyToBetti E T 5
        (Representatives.cochainClass K 5 (witnessOriginalNativePoleTopCocycle t))) := by
  exact witnessHolomorphicTopComplementClass_pullback witnessOriginalComplementComparisonOnTop
    witnessOriginalComplementComparisonOnTop_holomorphic (witnessOriginalNativePoleTopCocycle t)

#print axioms witnessOriginalComplementModel_finrank
#print axioms witnessOriginalNativeGlobalHolomorphic_Betti

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
