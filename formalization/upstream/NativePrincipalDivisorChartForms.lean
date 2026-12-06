import MumfordUpstream.NativePrincipalDivisorChart
import MumfordUpstream.HolomorphicFormChartTransport

/-! Ordinary restriction to the actual principal divisor is the native
holomorphic restriction to zero normal coordinate in its adapted chart. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MumfordUpstream.LogarithmicMeridian MumfordUpstream.NativeHolomorphicExteriorPullback
open MumfordUpstream.HolomorphicFormChartTransport
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Thom.SmoothAffineGlobalCoordinates.Constructions.Spec
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothDomainDimension.Algebraic
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option maxRecDepth 11000

variable (A : Type) [CommRing A] [Algebra ℂ A] [IsDomain A] [Algebra.Smooth ℂ A] (g : A)
  [IsDomain (Mumford.Cubic.hypersurfaceRing g)] [Algebra.Smooth ℂ (Mumford.Cubic.hypersurfaceRing g)]

private abbrev B := Mumford.Cubic.hypersurfaceRing g
private abbrev X := AffineComplexPoints.affineSchemeOver ℂ A
private abbrev Y := AffineComplexPoints.affineSchemeOver ℂ (B A g)
private abbrev D := AffineComplexPoints.affineAlgHomOverSpecEquiv ℂ A (B A g)
  (IsScalarTower.toAlgHom ℂ A (B A g))
private abbrev i := schemeComplexPoints.map (D A g)

variable {N : Type} [NormedAddCommGroup N] [NormedSpace ℂ N] [NormedSpace ℝ N]
  [IsScalarTower ℝ ℂ N] [FiniteDimensional ℂ N]
  (Q : OpenPartialHomeomorph (schemeComplexPoints (X A)) (N × ℂ))
  (hEquation : ∀ z ∈ Q.source, (Q z).2 = RegularFunctions.globalEvaluation z (affineTopEquation A g))
  (hQ : ContMDiffOn 𝓘(ℂ,Mambient A) 𝓘(ℂ,N × ℂ) ω Q Q.source)
  (hQ' : ContMDiffOn 𝓘(ℂ,N × ℂ) 𝓘(ℂ,Mambient A) ω Q.symm Q.target)
  (hDim : Module.finrank ℂ N = genericDifferentialRank ℂ (B A g))

private abbrev aChart := partialChartDiffeomorph Q ∞ (hQ.of_le le_top) (hQ'.of_le le_top)

private def dChart : Diffeomorph 𝓘(ℂ,Mdivisor A g) 𝓘(ℂ,N) (principalDivisorChartOpen A g Q)
    (normalZeroOpen (principalNormalChartOpen A Q)) ∞ :=
  let d := principalDivisorChartDiffeomorph A g Q hEquation hQ hQ' hDim
  ⟨d.toEquiv,d.contMDiff.of_le le_top,d.symm.contMDiff.of_le le_top⟩

include hEquation hDim in
theorem nativePrincipalDivisorRestriction_chart_eq_zero_iff (q : ℕ)
    (w : DeRhamComplex.forms (Mambient A) (principalAmbientChartOpen A Q) q) :
    (holomorphicExteriorToPushforward (D A g) q).val.app (op (principalAmbientChartOpen A Q)) w = 0 ↔
      nativeNormalZeroRestriction (principalNormalChartOpen A Q) q
        (HolomorphicPullback.pullback (aChart A Q hQ hQ').symm (aChart A Q hQ hQ').symm.contMDiff q w) = 0 := by
  let S := principalAmbientChartOpen A Q
  let T := principalNormalChartOpen A Q
  let e := aChart A Q hQ hQ'
  let d := dChart A g Q hEquation hQ hQ' hDim
  let f := analyticOpenRestriction (D A g) S
  let j := coordinateOpenMap (ContinuousLinearMap.inl ℂ N ℂ) (normalZeroOpen T) T (fun _ h => h)
  let hj : ContMDiff 𝓘(ℂ,N) 𝓘(ℂ,N × ℂ) ∞ j := coordinateOpenMap_contMDiff _ _ _ _
  have hf := analyticOpenRestriction_contMDiff (D A g) S
  have h : ⇑e ∘ f = j ∘ ⇑d := by
    funext x
    apply Subtype.ext
    change Q (i A g x.val) = ((Q (i A g x.val)).1,0)
    have h₀ := (affinePrincipalDivisorPoint_mem_range_iff A g (i A g x.val)).mp ⟨x.val,rfl⟩
    exact Prod.ext rfl ((hEquation (i A g x.val) x.property).trans h₀)
  exact holomorphicPullback_kernel_chart e d f hf j hj h q w

#print axioms nativePrincipalDivisorRestriction_chart_eq_zero_iff

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
