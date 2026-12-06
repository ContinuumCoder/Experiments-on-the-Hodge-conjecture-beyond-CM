import MumfordUpstream.NativePrincipalComplementChartForms
import MumfordUpstream.NativePrincipalDivisorChart

/-! The genuine holomorphic normal chart on the principal divisor,
with its exact horizontal point-map comparison. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Mumford.Cubic MumfordUpstream.LogarithmicMeridian MumfordUpstream.AffineNativeForms KaehlerDifferential Module
open MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Thom.SmoothAffineGlobalCoordinates.Constructions.Spec
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothDomainDimension.Algebraic
open scoped Manifold ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

variable (A : Type) [CommRing A] [Algebra ℂ A] [IsDomain A] [Algebra.Smooth ℂ A] (g : A)
  [IsDomain (hypersurfaceRing g)] [Algebra.Smooth ℂ (hypersurfaceRing g)]
  {N : Type} [NormedAddCommGroup N] [NormedSpace ℂ N] [NormedSpace ℝ N] [IsScalarTower ℝ ℂ N]
  [FiniteDimensional ℂ N]
  (Q : OpenPartialHomeomorph (schemeComplexPoints (AffineComplexPoints.affineSchemeOver ℂ A)) (N × ℂ))
  (hEquation : ∀ z ∈ Q.source, (Q z).2 = RegularFunctions.globalEvaluation z (affineTopEquation A g))
  (hQ : ContMDiffOn 𝓘(ℂ,Mambient A) 𝓘(ℂ,N × ℂ) ω Q Q.source)
  (hQ' : ContMDiffOn 𝓘(ℂ,N × ℂ) 𝓘(ℂ,Mambient A) ω Q.symm Q.target)
  (hDim : Module.finrank ℂ N = genericDifferentialRank ℂ (hypersurfaceRing g))

def normalizedPrincipalDivisorChart :
    Diffeomorph 𝓘(ℂ,Mdivisor A g) 𝓘(ℂ,N) (principalDivisorChartOpen A g Q)
      (normalZeroOpen (principalNormalChartOpen A Q)) ∞ :=
  let d := principalDivisorChartDiffeomorph A g Q hEquation hQ hQ' hDim
  ⟨d.toEquiv,d.contMDiff.of_le le_top,d.symm.contMDiff.of_le le_top⟩

local instance normalizedPrincipalAmbientIntegral : IsIntegral (affineOver A).left :=
  inferInstanceAs (IsIntegral (AffineComplexPoints.affineSchemeOver ℂ A).left)
local instance normalizedPrincipalAmbientSmooth : Smooth (affineOver A).hom :=
  inferInstanceAs (Smooth (AffineComplexPoints.affineSchemeOver ℂ A).hom)

variable [Module.Free A Ω[A⁄ℂ]]

theorem normalizedPrincipalDivisorChart_horizontal (z : principalDivisorChartOpen A g Q) :
    (normalizedAmbientChartDiffeomorph A Q hQ hQ'
      ⟨schemeComplexPoints.map (affinePrincipalDivisorMap A g) z.val,z.property⟩).val =
    ((normalizedPrincipalDivisorChart A g Q hEquation hQ hQ' hDim z).val,0) := by
  let k := affinePrincipalDivisorMap A g
  let x := schemeComplexPoints.map k z.val
  have h₀ := (affinePrincipalDivisorPoint_mem_range_iff A g x).mp ⟨z.val,rfl⟩
  change Q x = ((Q x).1,0)
  exact Prod.ext rfl ((hEquation x z.property).trans h₀)

#print axioms normalizedPrincipalDivisorChart_horizontal

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
