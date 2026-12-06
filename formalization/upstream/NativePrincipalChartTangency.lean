import MumfordUpstream.NativeAffinePrincipalNormalChart
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.IntrinsicSmoothClosedImmersion

/-! In a genuine normalized chart, the tangent space of a smooth
principal divisor maps onto the full horizontal coordinate space. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Filter KaehlerDifferential
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Thom.SmoothAffineGlobalCoordinates.Constructions.Spec
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothDomainDimension.Algebraic
open scoped ContDiff Manifold Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable (A : Type) [CommRing A] [Algebra ℂ A] [IsDomain A] [Algebra.Smooth ℂ A] (g : A)
  [IsDomain (Mumford.Cubic.hypersurfaceRing g)] [Algebra.Smooth ℂ (Mumford.Cubic.hypersurfaceRing g)]

private abbrev B := Mumford.Cubic.hypersurfaceRing g
private abbrev X := AffineComplexPoints.affineSchemeOver ℂ A
private abbrev Y := AffineComplexPoints.affineSchemeOver ℂ (B A g)
private abbrev D := AffineComplexPoints.affineAlgHomOverSpecEquiv ℂ A (B A g)
  (IsScalarTower.toAlgHom ℂ A (B A g))
private abbrev i := schemeComplexPoints.map (D A g)

variable {N : Type} [NormedAddCommGroup N] [NormedSpace ℂ N] [FiniteDimensional ℂ N]

/-- The derivative of the real chart's holomorphic tangential projection
on the strict divisor is a complex-linear bijection. -/
theorem nativePrincipalChartProjection_mfderiv_bijective
    (Q : OpenPartialHomeomorph (schemeComplexPoints (X A)) (N × ℂ))
    (hQ : Q.MDifferentiable 𝓘(ℂ,RegularSmoothness.NativeModel (X A)) 𝓘(ℂ,N × ℂ))
    (hEquation : ∀ z ∈ Q.source, (Q z).2 = RegularFunctions.globalEvaluation z (affineTopEquation A g))
    (hDim : Module.finrank ℂ N = genericDifferentialRank ℂ (B A g))
    (y : schemeComplexPoints (Y A g)) (hy : i A g y ∈ Q.source) :
    Function.Bijective (mfderiv 𝓘(ℂ,RegularSmoothness.NativeModel (Y A g)) 𝓘(ℂ,N)
      (fun z => (Q (i A g z)).1) y) := by
  let φ := D A g
  let f := Q ∘ i A g
  let p := fun z : schemeComplexPoints (Y A g) => (f z).1
  let j := ContinuousLinearMap.inl ℂ N ℂ
  let I := 𝓘(ℂ,RegularSmoothness.NativeModel (Y A g))
  let J := 𝓘(ℂ,RegularSmoothness.NativeModel (X A))
  let : IsClosedImmersion φ.left := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hi : MDifferentiableAt I J (i A g) y :=
    (IntrinsicSmoothSchemeMaps.contMDiff_nativeScheme_map φ ∞).mdifferentiableAt (by simp)
  have hq : MDifferentiableAt J 𝓘(ℂ,N × ℂ) Q (i A g y) :=
    (hQ.1 (i A g y) hy).mdifferentiableAt (Q.open_source.mem_nhds hy)
  have hf : MDifferentiableAt I 𝓘(ℂ,N × ℂ) f y := hq.comp y hi
  have h₁ : Function.Injective (mfderiv I 𝓘(ℂ,N × ℂ) f y) := by
    rw [show mfderiv I 𝓘(ℂ,N × ℂ) f y = (mfderiv J 𝓘(ℂ,N × ℂ) Q (i A g y)).comp
      (mfderiv I J (i A g) y) from mfderiv_comp y hq hi]
    exact (hQ.mfderiv_injective hy).comp
      (IntrinsicSmoothClosedImmersion.mfderiv_nativeScheme_closedImmersion_injective φ y)
  have hp : MDifferentiableAt I 𝓘(ℂ,N) p y :=
    ((ContinuousLinearMap.fst ℂ N ℂ).differentiableAt.mdifferentiableAt).comp y hf
  have hj : MDifferentiableAt 𝓘(ℂ,N) 𝓘(ℂ,N × ℂ) j (p y) := j.differentiableAt.mdifferentiableAt
  have hEq : f =ᶠ[𝓝 y] j ∘ p := by
    have hopen := Q.open_source.preimage (schemeComplexPoints.continuous_map φ)
    filter_upwards [hopen.mem_nhds hy] with z hz
    have hz₀ := (affinePrincipalDivisorPoint_mem_range_iff A g (i A g z)).mp ⟨z,rfl⟩
    exact Prod.ext rfl ((hEquation (i A g z) hz).trans hz₀)
  have h₂ : Function.Injective (mfderiv I 𝓘(ℂ,N) p y) := by
    intro a b hab
    apply h₁
    rw [hEq.mfderiv_eq, mfderiv_comp y hj hp]
    exact congrArg (fun v => tangentSpaceCast 𝓘(ℂ,N × ℂ) ((j ∘ p) y) (f y)
      (mfderiv 𝓘(ℂ,N) 𝓘(ℂ,N × ℂ) j (p y) v)) hab
  refine ⟨h₂,?_⟩
  have hE : Module.finrank ℂ (RegularSmoothness.NativeModel (Y A g)) = Module.finrank ℂ N := by
    rw [Module.finrank_fin_fun, hDim]
    exact (affineScheme_modelDimension (B A g) ((affineSchemePointHomeomorph (B A g)).symm y)).symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hE
    (f := (mfderiv I 𝓘(ℂ,N) p y).toLinearMap)).mp h₂

#print axioms nativePrincipalChartProjection_mfderiv_bijective

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
