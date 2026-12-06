import MumfordUpstream.AffineNativeCartierMeridianChart
import MumfordUpstream.HolomorphicMeridianRelativeBoundary

/-! The actual affine Cartier section dg/g realizes to the normalized
ordinary relative Thom class in the literal transverse coordinate. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace KaehlerDifferential
open MumfordUpstream.AffineNativeForms MumfordUpstream.HolomorphicFreeModuleGenerators
open MumfordUpstream.LogarithmicMeridian MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable (A : Type) [CommRing A] [Algebra ℂ A] [Module.Free A Ω[A⁄ℂ]]
  [IsIntegral (affineOver A).left] [Smooth (affineOver A).hom]

private abbrev Y := affineOver A
private abbrev D (g : A) := affineDivisorSchemeInclusion A g
private abbrev E (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] := RegularSmoothness.NativeModel X

variable {U : Over complexBase} [IsIntegral U.left] [Smooth U.hom]
  (j : U ⟶ Y A) [IsOpenImmersion j.left]
  {N : Type} [NormedAddCommGroup N] [NormedSpace ℂ N] [NormedSpace ℝ N]
  [IsScalarTower ℝ ℂ N] [FiniteDimensional ℂ N]
  (Q : OpenPartialHomeomorph (schemeComplexPoints (Y A)) (N × ℂ))
  (hQ : ContMDiffOn 𝓘(ℂ,E (Y A)) 𝓘(ℂ,N × ℂ) ω Q Q.source)
  (hQ' : ContMDiffOn 𝓘(ℂ,N × ℂ) 𝓘(ℂ,E (Y A)) ω Q.symm Q.target)

private abbrev S := (⟨Q.source,Q.open_source⟩ : Opens (schemeComplexPoints (Y A)))
private abbrev T := (⟨Q.target,Q.open_target⟩ : Opens (N × ℂ))
private abbrev P := normalChartPuncturedOpen (T A Q)
private abbrev R := principalComplementChartSource j Q
private abbrev κ : ℂ := 2 * (Real.pi : ℂ) * Complex.I
private def σ : TopCat.of (N × ℂ) ⟶ TopCat.of ℂ := TopCat.ofHom ⟨Prod.snd,continuous_snd⟩

theorem affineNativeCartierMeridian_relative_boundary (g : A) (hg : IsRegular g)
    (h : ∀ x, D A g x ∉ j.left.opensRange)
    (hEquation : ∀ z ∈ Q.source, (Q z).2 = RegularFunctions.globalEvaluation z (affineTopEquation A g))
    (hComplement : ∀ z ∈ Q.source, (Q z).2 ≠ 0 ↔ z ∈ Set.range (schemeComplexPoints.map j)) :
    let c := normalizedComplementChartDiffeomorph A j Q hQ hQ' hComplement
    let a := analyticUnitSectionOn (Y A) (S A Q) (affineLogNumeratorSection A 1 g hg (nativeLogMeridian g))
    let v : DeRhamComplex.forms (E U) (R A j Q) 1 :=
      (analyticCartierLogComplementMap j (D A g) 1 (affineDivisorSchemeInclusion_invertible A g hg) h).val.app
        (op (S A Q)) a
    let hσ : Set.MapsTo (σ (N := N)) (P A Q : Set (N × ℂ)) ({0}ᶜ : Set ℂ) := fun _ hz => hz.2
    ∃ w : ManifoldDeRham.manifoldClosedForms (N × ℂ) (P A Q) 1,
      w.val = κ⁻¹ • Holomorphic.DeRhamComplex.inclusion (N × ℂ) (P A Q) 1
        (HolomorphicPullback.pullback c.symm c.symm.contMDiff 1 v) ∧
      RelativeSequence.relativeCohomologyConnecting (ModuleCat.of ℂ ℂ)
        (TopCat.of (N × ℂ)) (P A Q : Set (N × ℂ)) 1
          (smoothClosedFormBettiClass (E := N × ℂ) (X := ↥(P A Q)) 1 w) =
      rationalToComplexRelativeCohomology (TopCat.of (N × ℂ)) (P A Q : Set (N × ℂ)) 2
        ((-WindingResidue.Constructions.ExponentialCocycle.windingNormalCoefficient) •
          RelativeSequence.relativeSingularCohomologyMap (ModuleCat.of ℚ ℚ) (σ (N := N)) hσ 2
            WindingResidue.Constructions.ExponentialCocycle.planeNormalClass) := by
  intro c a v hσ
  have h₀ := affineNativeCartierMeridian_chart A j Q hQ hQ' g hg h hEquation hComplement
  obtain ⟨w,hw,hB⟩ := holomorphicMeridianPullback_relative_boundary (σ (N := N)) (P A Q) hσ
    (normalCoordinateProjection_smooth (T A Q))
  refine ⟨w,?_,hB⟩
  let ι := Holomorphic.DeRhamComplex.inclusion (N × ℂ) (P A Q) 1
  let m := HolomorphicPullback.pullback (normalCoordinateProjection (T A Q))
    (normalCoordinateProjection_smooth (T A Q)) 1 normalizedHolomorphicMeridian
  have hκ : κ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hs := congrArg ι h₀
  rw [ι.map_smul] at hs
  calc
    w.val = ι m := hw
    _ = κ⁻¹ • (κ • ι m) := by rw [smul_smul, inv_mul_cancel₀ hκ,one_smul]
    _ = _ := congrArg (κ⁻¹ • ·) hs.symm

#print axioms affineNativeCartierMeridian_relative_boundary

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
