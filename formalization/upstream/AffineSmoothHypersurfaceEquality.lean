import MumfordUpstream.AffineBoundaryNormals
import MumfordUpstream.AnalyticHypersurfaceLocalEquality

/-! A regular local equation for a smooth quotient cuts out precisely
its complex-point image in an analytic neighborhood. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open Function Filter Set ChartedSpace
open MumfordUpstream.AffineTangentDualNumber
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothDomainDimension.Algebraic
open scoped Manifold ContDiff Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {A : Type} [CommRing A] [Algebra ℂ A] [IsDomain A] [Algebra.Smooth ℂ A]

private abbrev E (A : Type) [CommRing A] [Algebra ℂ A] [IsDomain A] :=
  Fin (genericDifferentialRank ℂ A) → ℂ

theorem affineSmoothDivisor_eq_regularZero_near (I : Ideal A) [IsDomain (A ⧸ I)]
    [Algebra.Smooth ℂ (A ⧸ I)] (y : affineComplexPoints (A ⧸ I))
    (hDim : genericDifferentialRank ℂ (A ⧸ I) + 1 = genericDifferentialRank ℂ A)
    {a : A} (ha : a ∈ I)
    (hNormal : affineNormalDifferential (y.comp (Ideal.Quotient.mkₐ ℂ I)) a ≠ 0) :
    ∀ᶠ z in 𝓝 (y.comp (Ideal.Quotient.mkₐ ℂ I)),
      z ∈ range (affineComplexPoints.comap (Ideal.Quotient.mkₐ ℂ I)) ↔ z a = 0 := by
  let B := A ⧸ I
  let q := Ideal.Quotient.mkₐ ℂ I
  let j := affineComplexPoints.comap q
  let x := j y
  let c := chartAt (E A) x
  let d := chartAt (E B) y
  let f : E A → ℂ := affineComplexPoints.eval a ∘ c.symm
  let g : E B → E A := fun z => c (j (d.symm z))
  have hx : x ∈ c.source := mem_chart_source _ _
  have hy : y ∈ d.source := mem_chart_source _ _
  have hgy : g (d y) = c x := congrArg (c ∘ j) (d.left_inv hy)
  have hAf : ContMDiff 𝓘(ℂ, E A) 𝓘(ℂ, ℂ) ω (affineComplexPoints.eval a) :=
    SmoothAffineMaps.contMDiff_smoothDomain_eval a ω
  have hAg : ContMDiff 𝓘(ℂ, E B) 𝓘(ℂ, E A) ω j :=
    SmoothAffineMaps.contMDiff_smoothDomain_comap q ω
  have hω : (ω : ℕ∞ω) ≠ 0 := by decide
  have hf : AnalyticAt ℂ f (c x) := by
    apply ContDiffAt.analyticAt
    have h := hAf.contMDiffAt (x := x)
    rw [contMDiffAt_iff] at h
    simpa [writtenInExtChartAt, c, f, extChartAt_coe_symm, extChartAt_coe,
      modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm] using
      h.2.contDiffAt (by simp)
  have hg : AnalyticAt ℂ g (d y) := by
    apply ContDiffAt.analyticAt
    have h := hAg.contMDiffAt (x := y)
    rw [contMDiffAt_iff] at h
    simpa [writtenInExtChartAt, g, c, d, x, Function.comp_def, extChartAt_coe_symm, extChartAt_coe,
      modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm] using
      h.2.contDiffAt (by simp)
  have hfDer : fderiv ℂ f (c x) = affineNormalDifferential x a := by
    exact (ImmersionChartDerivative.mfderiv_eq_preferredChartDerivative
      (hAf.mdifferentiableAt (x := x) hω)).symm
  have hgDer : fderiv ℂ g (d y) = nativeAffineDifferential q y := by
    exact (ImmersionChartDerivative.mfderiv_eq_preferredChartDerivative
      (hAg.mdifferentiableAt (x := y) hω)).symm
  have hInj : Injective (fderiv ℂ g (d y)) := by
    rw [hgDer]
    exact SmoothClosedImmersion.mfderiv_smoothDomain_comap_injective_of_surjective q
      Ideal.Quotient.mk_surjective y
  have hSurj : Surjective (fderiv ℂ f (g (d y))) := by
    rw [hgy,hfDer]
    let N := affineNormalDifferential x a
    obtain ⟨v,hv⟩ : ∃ v, N v ≠ 0 := by
      by_contra! hz
      change N ≠ 0 at hNormal
      exact hNormal (ContinuousLinearMap.ext (by simpa only [zero_apply] using hz))
    intro u
    exact ⟨(u / N v) • v, by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]⟩
  have hNear : ∀ᶠ z in 𝓝 (d y), j (d.symm z) ∈ c.source := by
    have hd : Tendsto d.symm (𝓝 (d y)) (𝓝 y) :=
      by simpa only [d.left_inv hy] using (d.continuousAt_symm (d.map_source hy)).tendsto
    exact ((hAg.continuous.tendsto y).comp hd).eventually (c.open_source.mem_nhds hx)
  have hV : ∀ᶠ z in 𝓝 (d y), f (g z) = 0 := by
    filter_upwards [hNear] with z hz
    change (c.symm (c (j (d.symm z)))) a = 0
    rw [c.left_inv hz]
    change (d.symm z) (Ideal.Quotient.mk I a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]
  obtain ⟨V,hSub,_,hZero⟩ := exists_local_image_eq_regularZero f g (d y) (hgy.symm ▸ hf)
    hg hV (by simpa only [Module.finrank_fin_fun] using hDim) hInj hSurj
    {w | j (d.symm w) ∈ c.source} hNear
  rw [hgy] at hZero
  have hPull := (c.continuousAt hx).tendsto.eventually hZero
  filter_upwards [c.open_source.mem_nhds hx,hPull] with z hz hZ
  constructor
  · rintro ⟨w,rfl⟩
    change w (Ideal.Quotient.mk I a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]
  · intro ht
    have hz₀ : f (c z) = 0 := by
      change (c.symm (c z)) a = 0
      rwa [c.left_inv hz]
    obtain ⟨u,hu,he⟩ := hZ.mpr hz₀
    exact ⟨d.symm u,c.injOn (hSub hu) hz he⟩

#print axioms affineSmoothDivisor_eq_regularZero_near

end
end MumfordUpstream.RelativeBoundaryCoordinates
