import MumfordUpstream.CompactSNCHorizontalGeometry
import MumfordUpstream.NormalCrossingIntegralCurves

/-! Tangency of a smooth ambient field preserves each actual
boundary component, including along its intersections with the others. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Set Filter
open Mumford.Betti Mumford.Cubic
open MumfordUpstream.RelativeBoundaryCoordinates
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open scoped Manifold Topology ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev P := MvPolynomial Unit ℂ

variable {A B : CS} {W : Variety} {j : A ⟶ W.toOver} (D : CompactSNCBoundary W j)

theorem CompactSNCBoundary.eventually_mem_component_of_integralCurve
    (f : W.toOver ⟶ B) (b : affineSchemeOver ℂ P ⟶ B) [IsOpenImmersion b.left]
    (V : B.left.Opens) (i : Fin D.count) (γ : ℝ → W.analyticSpace) (t : ℝ)
    (hxV : f.left (γ t).underlying ∈ V) (hxb : f.left (γ t).underlying ∈ range b.left)
    (hSmooth : Smooth (f.left ∣_ V))
    (hS : ∀ (hs : (D.activeAt (γ t).underlying).Nonempty)
      (k : Fin (D.intersections (D.activeAt (γ t).underlying) hs).count),
      let L := D.intersections (D.activeAt (γ t).underlying) hs
      let π : (L.piece k).toOver ⟶ W.toOver := Over.homMk
        (L.inclusion k ≫ (divisorIntersectionIdeal D.component D.inclusion
          (D.activeAt (γ t).underlying)).subschemeι) (L.overBase k)
      Smooth ((π ≫ f).left ∣_ V) ∨ Disjoint (range (π ≫ f).left) (V : Set B.left))
    (v : (x : W.analyticSpace) → TangentSpace 𝓘(ℝ,W.analyticModel) x)
    (hv : ContMDiffAt 𝓘(ℝ,W.analyticModel) (𝓘(ℝ,W.analyticModel)).tangent 1
      (fun x => (⟨x,v x⟩ : TangentBundle 𝓘(ℝ,W.analyticModel) W.analyticSpace)) (γ t))
    (ht : γ t ∈ D.analyticComponent i)
    (hTan : ∀ᶠ y in 𝓝 (γ t), y ∈ D.analyticComponent i →
      v y ∈ tangentOfVanishingIdeal (I := 𝓘(ℝ,W.analyticModel)) (D.analyticComponent i) y)
    (hγ : IsMIntegralCurveAt γ v t) :
    ∀ᶠ u in 𝓝 t, γ u ∈ D.analyticComponent i := by
  classical
  let x := γ t
  let s := D.activeAt x.underlying
  let J := {q // q ∈ s}
  let q : J := ⟨i,(D.mem_activeAt x.underlying i).mpr ht⟩
  obtain ⟨K,hK,hK',c,hSrc,hC,hInv,_,hEq⟩ := D.exists_nativeJointChart f b V x hxV hxb hSmooth hS
  let _ := hK
  let _ := hK'
  let E := ℂ × ((J → ℂ) × K)
  let d : E →L[ℝ] ℂ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℂ) q).comp
    ((ContinuousLinearMap.fst ℝ (J → ℂ) K).comp (ContinuousLinearMap.snd ℝ ℂ ((J → ℂ) × K)))
  let e : ℂ →L[ℝ] E := (0 : ℂ →L[ℝ] ℂ).prod
    ((ContinuousLinearMap.single (R := ℝ) (φ := fun _ : J => ℂ) q).prod (0 : ℂ →L[ℝ] K))
  have he (z : ℂ) : d (e z) = z := by
    change (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : J => ℂ) q z) q = z
    simp
  exact eventually_mem_boundary_of_integralCurve c d e he (D.analyticComponent i) v γ t
    hSrc ht (hC.of_le (by simp)) (hInv.of_le (by simp)) hv (hEq q) hTan hγ

#print axioms CompactSNCBoundary.eventually_mem_component_of_integralCurve

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
