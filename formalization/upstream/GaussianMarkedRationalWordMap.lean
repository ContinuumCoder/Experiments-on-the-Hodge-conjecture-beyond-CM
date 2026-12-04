import MumfordUpstream.NativeMarkedCubeSpan
import MumfordUpstream.GaussianWordTraceInvariance
import MumfordUpstream.GaussianEllipticCompanionMaps

/-! The rational normalized word map is available for every marked
curve comparison on the certified branch. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open Module CategoryTheory
open OAI.AlgebraicGeometry.ComplexMultiplication OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.AbelianVariety.BettiNumbers.Constructions.ExteriorCohomology
open WeightOne.CM EmbeddingDecomposition.CM
open Mumford.AbelianProducts Mumford.Betti Mumford.Cubic Mumford.QuaternionHodgeStructure
open MumfordUpstream.CyclicPeriodCompactCurve

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2350000

private abbrev K := PrimitiveDeckField .gaussian
private abbrev V (p : IncidenceIndex → ℂ) (hp : Function.Injective p) := compactPeriodVariety .gaussian p hp
private abbrev C (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :=
  auxiliaryCurveFactors (V p hp) gaussianEllipticFactor

variable {E : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [NumberField K] [NumberField.IsCMField K]
  [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ]
  [FiniteDimensional K E] [Algebra.IsSeparable K E]

private abbrev σ : K →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ K ℂ
private abbrev ε := Mumford.QuadraticCompanion.chosenType (primitiveDeckField_finrank .gaussian) σ
private abbrev H (m : MarkedPeriod E) :=
  hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem

theorem exists_gaussianMarkedRationalWordMap (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (m : MarkedPeriod E) (hE : finrank K E = 3)
    (B : CMKnownResults.CM.HodgeRealization (H m)) (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (τ : Fin 3 ≃ (E →ₐ[K] ℂ)) (f : (V p hp).toOver ⟶ B.abelianVariety.toOver)
    (q : GaussianEllipticCompanionData σ R) :
    let A := auxiliaryFactor B.abelianVariety R.abelianVariety
    let k := auxiliaryCurveMaps m B R (V p hp) gaussianEllipticFactor f q.map
    ∃ D : Module.End ℚ ((auxiliaryProduct B.abelianVariety R.abelianVariety).variety.rationalCohomology 5),
      ∃ T : nativeWordImage 4 A D →ₗ[ℚ] (productOfCurves (C p hp)).rationalCohomology 5,
        (T.baseChange ℂ).range = Submodule.span ℂ
          (Set.range (pulledProjectedWord m B R (C p hp) k τ)) := by
  intro A k
  have hK := primitiveDeckField_finrank .gaussian
  have hEdim : finrank ℚ E = 6 := by
    rw [← Module.finrank_mul_finrank ℚ K E, hK, hE]
  have hB : B.abelianVariety.variety.complexDimension = 6 := by
    have h := B.comparison.finrank_eq
    rw [Module.finrank_prod,hEdim,abelian_h1_finrank] at h
    omega
  have hR : R.abelianVariety.variety.complexDimension = 1 := by
    have h := R.comparison.finrank_eq
    rw [hK,abelian_h1_finrank] at h
    omega
  have hDim : 5 + 35 = 2 * (auxiliaryProduct B.abelianVariety R.abelianVariety).variety.complexDimension := by
    rw [auxiliaryProduct_complexDimension B.abelianVariety R.abelianVariety hB hR]
  obtain ⟨D,hD⟩ := exists_native_normalized_cube_spanned_by_orientations R m B hK hE τ 35 hDim
  let u := pullback (auxiliaryComparison (C p hp) (curveFactorProjection (C p hp))
    B.abelianVariety R.abelianVariety k) 5
  refine ⟨D, u.comp (nativeWordImage 4 A D).subtype, ?_⟩
  rw [LinearMap.baseChange_comp, LinearMap.range_comp, hD, Submodule.map_span]
  apply congrArg (Submodule.span ℂ)
  ext z
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨projectedOrientedWord B R τ i.1 i.2,⟨i,rfl⟩,rfl⟩

#print axioms exists_gaussianMarkedRationalWordMap

end
end MumfordUpstream.GaussianAuxiliaryCurves
