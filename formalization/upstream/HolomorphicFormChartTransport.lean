import MumfordUpstream.NativeHolomorphicExteriorPullback
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.RegularLocusComplement

/-! Pullback transports the kernel of restriction through a commuting
square of holomorphic charts. -/

namespace MumfordUpstream.HolomorphicFormChartTransport

open TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

section Domains

variable {E F M N : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E M] [ChartedSpace F N]

/-- A biholomorphic partial chart gives a diffeomorphism on its actual
open domain and range. -/
def partialChartDiffeomorph (e : OpenPartialHomeomorph M N) (r : ℕ∞ω)
    (he : ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,F) r e e.source)
    (he' : ContMDiffOn 𝓘(ℂ,F) 𝓘(ℂ,E) r e.symm e.target) :
    Diffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) (⟨e.source,e.open_source⟩ : Opens M)
      (⟨e.target,e.open_target⟩ : Opens N) r where
  toEquiv := e.toHomeomorphSourceTarget.toEquiv
  contMDiff_toFun := by
    let U : Opens M := ⟨e.source,e.open_source⟩
    let V : Opens N := ⟨e.target,e.open_target⟩
    let f : U → V := e.toHomeomorphSourceTarget
    change ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) r f
    apply (OAI.AlgebraicGeometry.ComplexPoints.Analytic.RegularLocusComplement.contMDiff_intoOpen_iff
      (𝕜 := ℂ) («E» := E) (F := F) V f r).mp
    let h : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) r (Subtype.val : U → M) := contMDiff_subtype_val
    intro x
    exact (he.contMDiffAt (e.open_source.mem_nhds x.property)).comp x (h x)
  contMDiff_invFun := by
    let U : Opens M := ⟨e.source,e.open_source⟩
    let V : Opens N := ⟨e.target,e.open_target⟩
    let f : V → U := e.toHomeomorphSourceTarget.symm
    change ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) r f
    apply (OAI.AlgebraicGeometry.ComplexPoints.Analytic.RegularLocusComplement.contMDiff_intoOpen_iff
      (𝕜 := ℂ) («E» := F) (F := E) U f r).mp
    let h : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,F) r (Subtype.val : V → N) := contMDiff_subtype_val
    intro x
    exact (he'.contMDiffAt (e.open_target.mem_nhds x.property)).comp x (h x)

end Domains

section Forms

variable {E₁ E₂ E₃ E₄ M₁ M₂ M₃ M₄ : Type}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedSpace ℂ E₁] [IsScalarTower ℝ ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedSpace ℂ E₂] [IsScalarTower ℝ ℂ E₂]
  [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [NormedSpace ℂ E₃] [IsScalarTower ℝ ℂ E₃]
  [NormedAddCommGroup E₄] [NormedSpace ℝ E₄] [NormedSpace ℂ E₄] [IsScalarTower ℝ ℂ E₄]
  [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace M₃] [TopologicalSpace M₄]
  [ChartedSpace E₁ M₁] [ChartedSpace E₂ M₂] [ChartedSpace E₃ M₃] [ChartedSpace E₄ M₄]
  [IsManifold 𝓘(ℂ,E₁) ∞ M₁] [IsManifold 𝓘(ℂ,E₂) ∞ M₂]
  [IsManifold 𝓘(ℂ,E₃) ∞ M₃] [IsManifold 𝓘(ℂ,E₄) ∞ M₄]

omit [IsManifold 𝓘(ℂ,E₃) ∞ M₃] [IsManifold 𝓘(ℂ,E₄) ∞ M₄] in
theorem holomorphicPullback_diffeomorph_symm
    (e : Diffeomorph 𝓘(ℂ,E₁) 𝓘(ℂ,E₂) M₁ M₂ ∞) (q : ℕ) (a : DeRhamComplex.forms E₂ M₂ q) :
    HolomorphicPullback.pullback e.symm e.symm.contMDiff q (HolomorphicPullback.pullback e e.contMDiff q a) = a := by
  rw [← HolomorphicPullback.pullback_comp]
  have h : ⇑e ∘ ⇑e.symm = (id : M₂ → M₂) := funext e.apply_symm_apply
  exact (show HolomorphicPullback.pullback (⇑e ∘ ⇑e.symm) _ q a = a from by
    simp only [h,HolomorphicPullback.pullback_id])

/-- In compatible coordinates, restriction is zero exactly when the
literal chart pullback restricts to zero on the coordinate divisor. -/
theorem holomorphicPullback_kernel_chart
    (e : Diffeomorph 𝓘(ℂ,E₁) 𝓘(ℂ,E₂) M₁ M₂ ∞)
    (d : Diffeomorph 𝓘(ℂ,E₃) 𝓘(ℂ,E₄) M₃ M₄ ∞)
    (f : M₃ → M₁) (hf : ContMDiff 𝓘(ℂ,E₃) 𝓘(ℂ,E₁) ∞ f)
    (j : M₄ → M₂) (hj : ContMDiff 𝓘(ℂ,E₄) 𝓘(ℂ,E₂) ∞ j)
    (h : ⇑e ∘ f = j ∘ ⇑d) (q : ℕ) (a : DeRhamComplex.forms E₁ M₁ q) :
    HolomorphicPullback.pullback f hf q a = 0 ↔
      HolomorphicPullback.pullback j hj q (HolomorphicPullback.pullback e.symm e.symm.contMDiff q a) = 0 := by
  let F := HolomorphicPullback.pullback f hf q a
  let P := HolomorphicPullback.pullback j hj q (HolomorphicPullback.pullback e.symm e.symm.contMDiff q a)
  let L := HolomorphicPullback.pullback d d.contMDiff q
  have hE : Function.Injective L := fun a b hab =>
    ((holomorphicPullback_diffeomorph_symm d q a).symm.trans
      (congrArg (HolomorphicPullback.pullback d.symm d.symm.contMDiff q) hab)).trans
      (holomorphicPullback_diffeomorph_symm d q b)
  have hEq : L P = F := by
    dsimp only [L,P,F]
    rw [← HolomorphicPullback.pullback_comp, ← HolomorphicPullback.pullback_comp]
    have he : ⇑e.symm ∘ (j ∘ ⇑d) = f := funext fun x =>
      (congrArg e.symm (congrFun h x)).symm.trans (e.symm_apply_apply (f x))
    simp only [he]
  change F = 0 ↔ P = 0
  rw [← hEq, ← L.map_zero]
  exact hE.eq_iff

#print axioms holomorphicPullback_kernel_chart

end Forms

end
end MumfordUpstream.HolomorphicFormChartTransport
