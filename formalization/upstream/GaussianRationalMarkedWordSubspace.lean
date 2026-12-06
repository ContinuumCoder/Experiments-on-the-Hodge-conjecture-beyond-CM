import MumfordUpstream.QuaternionGaussianCurvePairing
import MumfordUpstream.GaussianEllipticCompanionMaps
import MumfordUpstream.GaussianCurveGraphProduct

/-! The calibrated Gaussian period comparison produces the rational
word subspace and its nondegenerate middle pairing together. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open CategoryTheory Module
open Mumford.Betti Mumford.Cubic Mumford.CyclicPeriodField
open Mumford.AbelianProducts Mumford.QuaternionHodgeStructure Mumford.QuaternionTriple
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.AbelianVariety.BettiNumbers.Constructions.ExteriorCohomology
open WeightOne.CM EmbeddingDecomposition.CM

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

private abbrev K := PrimitiveDeckField .gaussian
private abbrev hK := primitiveDeckField_finrank .gaussian
private abbrev C (p : IncidenceIndex → ℂ) (hp : Function.Injective p) := compactPeriodVariety .gaussian p hp
private abbrev L (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :=
  auxiliaryCurveFactors (C p hp) gaussianEllipticFactor
private abbrev P := gaussianCompactBettiProduct

variable {E : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [NumberField K] [NumberField.IsCMField K]
  [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ]

private abbrev σ : K →ₐ[ℚ] ℂ := IsScalarTower.toAlgHom ℚ K ℂ
private abbrev ε := Mumford.QuadraticCompanion.chosenType hK σ
private abbrev H (m : MarkedPeriod E) :=
  hodgeStructure E m.holomorphicAt m.antiholomorphicAt m.complementary m.conjugate_mem

theorem exists_gaussianRationalMarkedWordSubspace
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (m : MarkedPeriod E)
    (hE : finrank K E = 3) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (B : CMKnownResults.CM.HodgeRealization (H m))
    (R : CMKnownResults.CM.HodgeRealization ε.hodgeStructure)
    (q : GaussianEllipticCompanionData σ R) (f : (C p hp).toOver ⟶ B.abelianVariety.toOver)
    (s : ℚ) (hs : s ≠ 0)
    (hCup : ∀ u v, compactPeriodRationalCup .gaussian p hp
      (pullback f 1 (B.comparison u)) (pullback f 1 (B.comparison v)) =
        s * m.auxiliaryTracePolarization.form u v) :
    let curves := L p hp
    let g := auxiliaryCurveMaps m B R (C p hp) gaussianEllipticFactor f q.map
    let pull := pullback (auxiliaryComparison curves (curveFactorProjection curves)
      B.abelianVariety R.abelianVariety g) 5
    ∃ D : Module.End ℚ ((auxiliaryProduct B.abelianVariety R.abelianVariety).variety.rationalCohomology 5),
      let S := nativeWordImage 4 (auxiliaryFactor B.abelianVariety R.abelianVariety) D
      let T : S →ₗ[ℚ] (P p hp).rationalCohomology 5 := pull.comp S.subtype
      (T.baseChange ℂ).range = Submodule.span ℂ (Set.range (pulledProjectedWord m B R curves g τ)) ∧
      Function.Injective T ∧
      ∀ x : S, (∀ y : S, pairing (P p hp) 5 5 (by rw [gaussianCompactBettiProduct_dimension])
        (T y) (T x) = 0) → x = 0 := by
  intro curves g pull
  obtain ⟨hL,d,hd,hDual⟩ :=
    gaussian_auxiliary_dual_curve_pairing_of_companionData p hp m hE τ B R q f s hs hCup
  have hEdim : finrank ℚ E = 6 := by
    rw [← Module.finrank_mul_finrank ℚ K E,hK,hE]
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
  obtain ⟨D,hD,hi,hND⟩ := exists_pulledNormalizedCube_of_dual_pairing m B R curves g τ
    hK hE 35 hDim hL d hd hDual
  refine ⟨D,?_,hi,hND⟩
  rw [LinearMap.baseChange_comp, LinearMap.range_comp, hD, Submodule.map_span]
  apply congrArg (Submodule.span ℂ)
  ext z
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨projectedOrientedWord B R τ i.1 i.2,⟨i,rfl⟩,rfl⟩

#print axioms exists_gaussianRationalMarkedWordSubspace

end
end MumfordUpstream.GaussianAuxiliaryCurves
