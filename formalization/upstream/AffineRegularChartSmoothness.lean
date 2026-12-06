import OAI.AlgebraicGeometry.Comparison.Betti.RegularSmoothness
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! Regular coordinates on an explicitly supplied open affine scheme
are smooth for the canonical complex-point manifold atlas. -/

namespace MumfordUpstream.AffineRegularChartSmoothness

open AlgebraicGeometry CategoryTheory Set
open OAI.AlgebraicGeometry.Comparison.Betti.RegularSmoothness
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SmoothSchemeManifold
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.IntrinsicSmoothSchemeManifold
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

variable {X : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
  (A : CommAlgCat ℂ) (i : affineSchemeOver ℂ A ⟶ X) [IsOpenImmersion i.left]
  {n : ℕ} (e : OpenPartialHomeomorph (affineComplexPoints A) (Fin n → ℂ))
  (he : e ∈ affineRegularAtlas A n)

private abbrev c := affineChartOnScheme A i e

include he

theorem affineChartOnScheme_symm_contMDiffOn :
    ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, NativeModel X) ω (c A i e).symm (c A i e).target := by
  apply contMDiffOn_iff_target.mpr
  refine ⟨(c A i e).continuousOn_invFun,fun y => ?_⟩
  let d := chartAt (NativeModel X) y
  have hd : d ∈ schemeRegularAtlas X _ := chart_mem_atlas (NativeModel X) y
  obtain ⟨U,hU,b,hb,hd⟩ := hd
  let B := schemeComplexPoints.affineOpenAlgebra X U
  let j := schemeComplexPoints.affineOpenSchemeMap X U hU
  have h := AffineOpenTransitions.contDiffOn_affineOpenChartTransition A B i j e b he hb
  rw [contMDiffOn_iff_contDiffOn]
  change ContDiffOn ℂ ω ((extChartAt 𝓘(ℂ,NativeModel X) y) ∘ (c A i e).symm) _
  simp only [extChartAt_coe,extChartAt_source,modelWithCornersSelf_coe,Function.id_comp]
  change ContDiffOn ℂ ω (d ∘ (c A i e).symm) ((c A i e).target ∩ (c A i e).symm ⁻¹' d.source)
  rw [hd]
  exact h.congr (fun _ _ => rfl)

theorem affineChartOnScheme_contMDiffOn :
    ContMDiffOn 𝓘(ℂ, NativeModel X) 𝓘(ℂ, Fin n → ℂ) ω (c A i e) (c A i e).source := by
  apply contMDiffOn_iff.mpr
  refine ⟨(c A i e).continuousOn_toFun,fun y _ => ?_⟩
  let d := chartAt (NativeModel X) y
  have hd : d ∈ schemeRegularAtlas X _ := chart_mem_atlas (NativeModel X) y
  obtain ⟨U,hU,b,hb,hd⟩ := hd
  let B := schemeComplexPoints.affineOpenAlgebra X U
  let j := schemeComplexPoints.affineOpenSchemeMap X U hU
  have h := AffineOpenTransitions.contDiffOn_affineOpenChartTransition B A j i b e hb he
  simp only [extChartAt_coe,extChartAt_coe_symm,extChartAt_source,extChartAt_target,
    modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,chartAt_self_eq,
    OpenPartialHomeomorph.refl_apply,OpenPartialHomeomorph.refl_source,
    Set.preimage_univ,Set.preimage_id,Set.range_id,Set.inter_univ,Function.id_comp,Function.comp_id]
  change ContDiffOn ℂ ω ((c A i e) ∘ d.symm) (d.target ∩ d.symm ⁻¹' (c A i e).source)
  rw [hd]
  exact h.congr (fun _ _ => rfl)

#print axioms affineChartOnScheme_symm_contMDiffOn
#print axioms affineChartOnScheme_contMDiffOn

end
end MumfordUpstream.AffineRegularChartSmoothness
