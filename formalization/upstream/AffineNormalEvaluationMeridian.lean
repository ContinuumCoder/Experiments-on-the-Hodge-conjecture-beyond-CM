import MumfordUpstream.AffineNormalizedNormalEvaluation
import MumfordUpstream.AffineLogMeridianNormalization
import MumfordUpstream.HolomorphicNormalChartPoincare
import MumfordUpstream.SmoothLocalizationEvaluation

/-! The literal algebraic logarithmic numerator in the normalized affine
chart has the ordinary complex-oriented meridian boundary. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Set
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.Analysis.DifferentialForms.Manifold
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo
open MumfordUpstream.LogarithmicMeridian
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable {A N ι : Type} [CommRing A] [Algebra ℂ A]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedSpace ℂ N]
  [IsScalarTower ℝ ℂ N] [FiniteDimensional ℂ N] [Fintype ι] [LinearOrder ι]

variable {n : ℕ} (e : OpenPartialHomeomorph (AffineComplexPoints.affineComplexPoints A) (Fin n → ℂ))
  (he : e ∈ OAI.AlgebraicGeometry.ComplexPoints.Analytic.SmoothSchemeManifold.affineRegularAtlas A n)
  (q : OpenPartialHomeomorph (Fin n → ℂ) (N × ℂ))
  (hS : q.source ⊆ e.target) (hQ : DifferentiableOn ℂ q.symm q.target)

private abbrev W := ChartEquiv.chartTargetOpen q
private abbrev U := normalChartPuncturedOpen (W q)
private abbrev κ := 2 * (Real.pi : ℂ) * Complex.I

private def chartInclusion : C(U q,W q) :=
  ⟨Opens.inclusion (show U q ≤ W q from fun _ hz => hz.1), continuous_subtype_val.subtype_mk _⟩

private def puncturedNormalEvaluation : A →ₐ[ℂ] C(U q,ℂ) :=
  (ContinuousMap.compRightAlgHom ℂ ℂ (chartInclusion q)).comp (normalizedNormalEvaluation e he q hS hQ)

theorem puncturedNormalEvaluation_smooth (a : A) :
    ContMDiff 𝓘(ℝ,N × ℂ) 𝓘(ℝ,ℂ) ∞ (puncturedNormalEvaluation e he q hS hQ a) := by
  have h := Holomorphic.contMDiff_real_of_complex (normalizedNormalEvaluation_contMDiff e he q hS hQ a)
  exact h.comp (contMDiff_inclusion (I := 𝓘(ℝ,N × ℂ)) (show U q ≤ W q from fun _ hz => hz.1))

omit [NormedSpace ℝ N] [IsScalarTower ℝ ℂ N] in
theorem puncturedNormalEvaluation_equation (g : A)
    (hG : ∀ v, (q v).2 = e.symm v g) (z : U q) :
    puncturedNormalEvaluation e he q hS hQ g z = z.val.2 :=
  normalizedNormalEvaluation_equation e he q hS hQ g hG (chartInclusion q z)

private def normalProjection : TopCat.of (N × ℂ) ⟶ TopCat.of ℂ := TopCat.ofHom ⟨Prod.snd,continuous_snd⟩

/-- The native `dg/g` in the actual affine product chart realizes to
the normalized ordinary meridian after division by its literal `2πi` period. -/
theorem affineNormalizedNativeLogMeridian_boundary
    (b : Module.Basis ι A Ω[A⁄ℂ]) (g : A) (hg : IsRegular g)
    (hG : ∀ v, (q v).2 = e.symm v g) :
    let B := Localization.Away g
    let φ := puncturedNormalEvaluation e he q hS hQ
    let hz : ∀ x : U q, φ g x ≠ 0 := fun x => (puncturedNormalEvaluation_equation e he q hS hQ g hG x).symm ▸ x.property.2
    let ψ := smoothAwayEvaluation (B := B) g φ hz
    let hs := smoothAwayEvaluation_contMDiff (B := B) g φ (puncturedNormalEvaluation_smooth e he q hS hQ) hz
    let u := (IsLocalization.Away.algebraMap_isUnit (S := B) g).unit
    let hu : (u : B) = algebraMap A B g := (IsLocalization.Away.algebraMap_isUnit (S := B) g).unit_spec
    let h : Set.MapsTo (normalProjection (N := N)) (U q : Set (N × ℂ)) ({0}ᶜ : Set ℂ) := fun _ hx => hx.2
    ∃ a : ManifoldDeRham.manifoldClosedForms (N × ℂ) (U q) 1,
      a.val = κ⁻¹ • (nativeLogToSmoothComplement b g hg u hu ψ hs).f 1 (nativeLogMeridian g) ∧
      RelativeSequence.relativeCohomologyConnecting (ModuleCat.of ℂ ℂ)
        (TopCat.of (N × ℂ)) (U q : Set (N × ℂ)) 1
        (smoothClosedFormBettiClass (E := N × ℂ) (X := ↥(U q)) 1 a) =
      rationalToComplexRelativeCohomology (TopCat.of (N × ℂ)) (U q : Set (N × ℂ)) 2
        ((-WindingResidue.Constructions.ExponentialCocycle.windingNormalCoefficient) •
          RelativeSequence.relativeSingularCohomologyMap (ModuleCat.of ℚ ℚ) (normalProjection (N := N)) h 2
            WindingResidue.Constructions.ExponentialCocycle.planeNormalClass) := by
  intro B φ hz ψ hs u hu h
  have hEval (x : U q) : ψ (u : B) x = normalProjection x.val := by
    change ψ (u : B) x = x.val.2
    rw [hu,smoothAwayEvaluation_algebraMap]
    exact puncturedNormalEvaluation_equation e he q hS hQ g hG x
  have hSmooth : ContMDiff 𝓘(ℝ,N × ℂ) 𝓘(ℝ,ℂ) ∞
      (logarithmicEquationRestriction (normalProjection (N := N)) (U q) h) := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    exact contDiff_snd.contMDiff.comp contMDiff_subtype_val
  obtain ⟨a,ha,hδ⟩ := algebraicUnitLogarithmic_complex_Thom_boundary
    (normalProjection (N := N)) (U q) h hSmooth ψ hs u hEval
  exact ⟨a,ha.trans (congrArg (κ⁻¹ • ·) (nativeLogMeridian_toSmooth b g hg u hu ψ hs).symm),hδ⟩

#print axioms affineNormalizedNativeLogMeridian_boundary

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
