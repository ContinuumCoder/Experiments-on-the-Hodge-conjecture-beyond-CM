import MumfordUpstream.CompactSNCPointNeighborhood
import MumfordUpstream.NativeAffineChartRegularity
import MumfordUpstream.ProjectiveLineAffineParameterChart

/-! The affine normal coordinates give a local chart on the native
complex manifold, with the original parameter as its first coordinate. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Set Filter ChartedSpace
open Mumford.Betti
open MumfordUpstream.RelativeBoundaryCoordinates
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothDomainDimension.Algebraic
open scoped Manifold Topology ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

attribute [local instance] OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves.sectionAlgebra

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev P := MvPolynomial Unit ℂ
private abbrev R {W : Variety} (U : W.carrier.affineOpens) := Γ(W.toOver.left,U.1)
private abbrev E {W : Variety} (U : W.carrier.affineOpens) [IsDomain (R U)] :=
  Fin (genericDifferentialRank ℂ (R U)) → ℂ

variable {A B : CS} {W : Variety} {j : A ⟶ W.toOver} (D : CompactSNCBoundary W j)

theorem CompactSNCBoundary.HasJointAffineChart.toNative
    (f : W.toOver ⟶ B) (b : affineSchemeOver ℂ P ⟶ B) [IsOpenImmersion b.left]
    (U : W.carrier.affineOpens) [IsDomain (R U)] [Algebra.Smooth ℂ (R U)]
    (z : affineComplexPoints (R U)) (a : P →ₐ[ℂ] R U) (s : Finset (Fin D.count))
    (ha : affineAlgHomOverSpecEquiv ℂ P (R U) a ≫ b =
      schemeComplexPoints.affineOpenSchemeMap W.toOver U.1 U.2 ≫ f)
    (h : D.HasJointAffineChart U s z (a (MvPolynomial.X ()))) :
    let x := schemeComplexPoints.affineOpenPointMap W.toOver U.1 U.2 z
    let b₀ := (parameterChartOnComplexPoints b).symm ∘ schemeComplexPoints.map f
    let J := {i // i ∈ s}
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : NormedSpace ℝ K)
      (c : OpenPartialHomeomorph W.analyticSpace (ℂ × ((J → ℂ) × K))),
      x ∈ c.source ∧
      ContMDiffAt 𝓘(ℝ,W.analyticModel) 𝓘(ℝ,ℂ × ((J → ℂ) × K)) ∞ c x ∧
      ContMDiffAt 𝓘(ℝ,ℂ × ((J → ℂ) × K)) 𝓘(ℝ,W.analyticModel) ∞ c.symm (c x) ∧
      (∀ᶠ y in 𝓝 x, b₀ y = (c y).1) ∧
      ∀ i : J, ∀ᶠ y in 𝓝 x, y.underlying ∈ range (D.inclusion i.1).left ↔
        (c y).2.1 i = 0 := by
  classical
  let J := {i // i ∈ s}
  let x := schemeComplexPoints.affineOpenPointMap W.toOver U.1 U.2 z
  let c₀ := chartAt (E U) z
  let u : affineSchemeOver ℂ (R U) ⟶ W.toOver := schemeComplexPoints.affineOpenSchemeMap W.toOver U.1 U.2
  let : IsOpenImmersion u.left := inferInstanceAs (IsOpenImmersion U.2.fromSpec)
  let R₀ := CommAlgCat.of ℂ (R U)
  let d := SmoothSchemeManifold.affineChartOnScheme R₀ u c₀
  have hx : x ∈ d.source := ⟨z,mem_chart_source _ _,rfl⟩
  have hdx : d x = c₀ z := SmoothSchemeManifold.affineChartOnScheme_apply R₀ u c₀ z
  let : IsIntegral W.toOver.left := inferInstanceAs (IsIntegral W.carrier)
  let : Smooth W.toOver.hom := inferInstanceAs (Smooth W.structureMap)
  have hNative := real_liftedAffineChart_contMDiffAt R₀ u z (∞ : ℕ∞ω)
  obtain ⟨n,_,hEq,e,he,hEval,hAn,hInv⟩ := h
  let g : E U → ℂ × (J → ℂ) := fun y =>
    ((c₀.symm y) (a (MvPolynomial.X ())),fun i => (c₀.symm y) (n i))
  let K := (fderiv ℂ g (c₀ z)).ker
  let L : ((ℂ × (J → ℂ)) × K) ≃L[ℝ] (ℂ × ((J → ℂ) × K)) :=
    ContinuousLinearEquiv.prodAssoc ℝ ℂ (J → ℂ) K
  let c := (d.trans e).trans L.toHomeomorph.toOpenPartialHomeomorph
  have he₀ : d x ∈ e.source := by rw [hdx]; exact he
  have hxC : x ∈ c.source := ⟨⟨hx,he₀⟩,trivial⟩
  have hA : ContMDiffAt 𝓘(ℝ,E U) 𝓘(ℝ,(ℂ × (J → ℂ)) × K) ∞ e (d x) := by
    rw [hdx]
    exact (hAn.contDiffAt.restrict_scalars ℝ).contMDiffAt.of_le le_top
  have hI : ContMDiffAt 𝓘(ℝ,(ℂ × (J → ℂ)) × K) 𝓘(ℝ,E U) ∞ e.symm (e (d x)) := by
    rw [hdx]
    exact (hInv.contDiffAt.restrict_scalars ℝ).contMDiffAt.of_le le_top
  refine ⟨K,inferInstance,inferInstance,c,hxC,?_,?_,?_,?_⟩
  · exact (L.contDiff (n := ∞)).contDiffAt.contMDiffAt.comp x (hA.comp x hNative.1)
  · have h₀ : L.symm (c x) = e (d x) := L.symm_apply_apply _
    have h₁ : e.symm (e (d x)) = d x := e.left_inv he₀
    change ContMDiffAt 𝓘(ℝ,ℂ × ((J → ℂ) × K)) 𝓘(ℝ,W.analyticModel) ∞
      (d.symm ∘ e.symm ∘ L.symm) (c x)
    exact (h₁.symm ▸ hNative.2).comp (c x) ((h₀.symm ▸ hI).comp (c x)
      (L.symm.contDiff (n := ∞)).contDiffAt.contMDiffAt)
  · filter_upwards [d.open_source.mem_nhds hx] with y hy
    let w := c₀.symm (d y)
    have hw : schemeComplexPoints.affineOpenPointMap W.toOver U.1 U.2 w = y := d.left_inv hy
    have hPoint := schemeComplexPoints.affinePointMap_comap
      (CommAlgCat.of ℂ P) R₀ a b w
    rw [ha,schemeComplexPoints.affinePointMap_comp] at hPoint
    have hn := parameterChartOnComplexPoints_coordinate b (w.comp a)
    change (parameterChartOnComplexPoints b).symm (schemeComplexPoints.map f y) = (c y).1
    have hParY : schemeComplexPoints.map f y =
        schemeComplexPoints.affinePointMap (CommAlgCat.of ℂ P) b (w.comp a) :=
      (congrArg (schemeComplexPoints.map f) hw.symm).trans hPoint
    exact (congrArg (parameterChartOnComplexPoints b).symm hParY).trans
      (hn.trans (congrArg Prod.fst (hEval (d y))).symm)
  · intro i
    have hDz : Tendsto (c₀.symm ∘ d) (𝓝 x) (𝓝 z) := by
      have h₁ : d x ∈ c₀.target := hdx.symm ▸ c₀.map_source (mem_chart_source _ _)
      have h₂ : c₀.symm (d x) = z := by rw [hdx,c₀.left_inv (mem_chart_source _ _)]
      have hD := (c₀.continuousAt_symm h₁).tendsto.comp (d.continuousAt hx).tendsto
      rwa [h₂] at hD
    filter_upwards [d.open_source.mem_nhds hx,hDz.eventually (hEq i)] with y hy hY
    have hw : schemeComplexPoints.affineOpenPointMap W.toOver U.1 U.2 (c₀.symm (d y)) = y := d.left_inv hy
    change (schemeComplexPoints.affineOpenPointMap W.toOver U.1 U.2 (c₀.symm (d y))).underlying ∈
      range (D.inclusion i.1).left ↔ (c₀.symm (d y)) (n i) = 0 at hY
    rw [hw] at hY
    change y.underlying ∈ range (D.inclusion i.1).left ↔ (e (d y)).1.2 i = 0
    exact hY.trans (congrArg (fun p : ℂ × (J → ℂ) => p.2 i = 0) (hEval (d y)).symm |>.to_iff)

#print axioms CompactSNCBoundary.HasJointAffineChart.toNative

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
