import MumfordUpstream.RelativeSmoothAffineCoordinate
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.SmoothAffineMaps
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.ImmersionChartDerivative

/-! Smoothness over affine space implies surjectivity of the actual
analytic differential in the native point-manifold structure. -/

namespace MumfordUpstream.RelativeSmoothAffineCoordinate

open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothDomainDimension.Algebraic
open Set Filter Function ChartedSpace
open scoped ContDiff Manifold Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {A ι : Type} [CommRing A] [Algebra ℂ A] [Fintype ι] [DecidableEq ι]
  [Algebra (MvPolynomial ι ℂ) A] [IsScalarTower ℂ (MvPolynomial ι ℂ) A]
  [IsDomain A] [Algebra.Smooth ℂ A] [Algebra.Smooth (MvPolynomial ι ℂ) A]

private abbrev E := Fin (genericDifferentialRank ℂ A) → ℂ

def relativeAffineCoordinate (x : affineComplexPoints A) (i : ι) : ℂ :=
  x (algebraMap (MvPolynomial ι ℂ) A (MvPolynomial.X i))

theorem relativeAffineCoordinate_contMDiff :
    ContMDiff 𝓘(ℂ, E (A := A)) 𝓘(ℂ, ι → ℂ) ω (relativeAffineCoordinate (A := A) (ι := ι)) := by
  apply contMDiff_pi_space.mpr
  intro i
  exact SmoothAffineMaps.contMDiff_smoothDomain_eval _ ω

theorem relativeAffineCoordinate_mfderiv_surjective (x : affineComplexPoints A) :
    Function.Surjective
      (mfderiv 𝓘(ℂ, E (A := A)) 𝓘(ℂ, ι → ℂ) (relativeAffineCoordinate (A := A) (ι := ι)) x) := by
  classical
  obtain ⟨J,hJ,j,U,hx,hU,_,hEval⟩ := exists_relativeSmoothAffineCoordinate (ι := ι) x
  let _ : Fintype J := hJ
  let c := chartAt (E (A := A)) x
  let x₀ := U x
  let O := U.symm.trans c
  let F := relativeAffineCoordinate (A := A) (ι := ι)
  let D : E (A := A) → ι → ℂ := F ∘ c.symm
  have hc : c ∈ SmoothSchemeManifold.affineRegularAtlas A (genericDifferentialRank ℂ A) :=
    chart_mem_atlas _ _
  obtain ⟨g,hg,hRat⟩ := hc.2
  have hx₀ : x₀ ∈ O.source := by
    change U x ∈ U.target ∧ U.symm (U x) ∈ c.source
    exact ⟨U.map_source hx, (U.left_inv hx).symm ▸ mem_chart_source _ _⟩
  have hO : ContDiffAt ℂ ω O x₀ :=
    (SmoothSchemeManifold.contDiffOn_affineChartTransition U c hEval g hg hRat).contDiffAt
      (O.open_source.mem_nhds hx₀)
  have hDc : ContDiffAt ℂ ω D (c x) := by
    have hD : ContDiffOn ℂ ω D c.target := by
      apply contDiffOn_pi.mpr
      intro i
      exact hc.1 (algebraMap (MvPolynomial ι ℂ) A (MvPolynomial.X i))
    exact hD.contDiffAt (c.open_target.mem_nhds (c.map_source (mem_chart_source _ _)))
  have hxc : O x₀ = c x := congrArg c (U.left_inv hx)
  have hD : ContDiffAt ℂ ω D (O x₀) := hxc.symm ▸ hDc
  let L : (J → ℂ) →L[ℂ] (ι → ℂ) := ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (j i))
  have hL : D ∘ O =ᶠ[𝓝 x₀] L := by
    filter_upwards [O.open_source.mem_nhds hx₀] with z hz
    change z ∈ U.target ∧ U.symm z ∈ c.source at hz
    change F (c.symm (c (U.symm z))) = _
    rw [c.left_inv hz.2]
    funext i
    change (U.symm z) (algebraMap _ _ (MvPolynomial.X i)) = z (j i)
    rw [← hU (U.symm z) (U.map_target hz.1) i, U.right_inv hz.1]
  have hω : (ω : ℕ∞ω) ≠ 0 := by decide
  have hDer := ((hD.differentiableAt hω).hasFDerivAt.comp x₀ (hO.differentiableAt hω).hasFDerivAt).congr_of_eventuallyEq
    hL.symm
  have he : fderiv ℂ D (O x₀) ∘L fderiv ℂ O x₀ = L :=
    hDer.fderiv.symm.trans L.hasFDerivAt.fderiv
  have hSurjL : Function.Surjective L := by
    intro y
    refine ⟨Function.extend j y 0,?_⟩
    funext i
    exact j.injective.extend_apply y 0 i
  have hSurj : Function.Surjective (fderiv ℂ D (c x)) := by
    rw [← hxc]
    intro y
    obtain ⟨z,hz⟩ := hSurjL y
    refine ⟨fderiv ℂ O x₀ z,?_⟩
    exact (DFunLike.congr_fun he z).trans hz
  have hm := ImmersionChartDerivative.mfderiv_eq_preferredChartDerivative
    ((relativeAffineCoordinate_contMDiff (A := A) (ι := ι)).mdifferentiableAt (by simp) (x := x))
  exact (congrArg (fun T : E (A := A) →L[ℂ] (ι → ℂ) => Function.Surjective T) hm).mpr hSurj

#print axioms relativeAffineCoordinate_mfderiv_surjective

end
end MumfordUpstream.RelativeSmoothAffineCoordinate
