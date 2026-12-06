import MumfordUpstream.CyclicPeriodCompactPaths
import MumfordUpstream.CyclicEisensteinSmoothProjective
import OAI.AlgebraicGeometry.Comparison.Betti.RegularSmoothness
import OAI.AlgebraicGeometry.ComplexPoints.Analytic.IntrinsicSmoothSchemeMaps

/-! Analytic sheets of the explicit Kummer curve in its native complex atlas. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Filter Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Betti
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open scoped ContDiff Manifold Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

local notation "X" => (compactPeriodOver b p hp)
local notation "A" => (CommAlgCat.of ℂ (UnbranchedCoverRing b p))
local notation "M" => (schemeComplexPoints X)

local instance : IsIntegral (X).left := compactPeriodCurve_isIntegral b p hp
local instance : Smooth (X).hom := by
  cases b
  · exact compactGaussianStructureMap_smooth p hp
  · exact compactEisensteinStructureMap_smooth p hp

local notation "E" => RegularSmoothness.NativeModel X

/-- The original sheet parameter and root, evaluated in the compact scheme. -/
def compactPeriodDiskPoint (D : UnbranchedAnalyticDisk b p) (t : ℂ) : M :=
  schemeComplexPoints.affinePointMap A (compactPeriodUnbranchedOpenOver b p hp) (diskAffineEval D t)

theorem compactPeriodDiskPoint_eq_pathInclusion (D : UnbranchedAnalyticDisk b p)
    {t : ℂ} (ht : t ∈ Metric.ball D.center D.radius) :
    compactPeriodDiskPoint b p hp D t = compactPeriodPathInclusion b p hp (D.point t ht) := by
  rw [compactPeriodDiskPoint, diskAffineEval_eq_homeomorph_symm D ht,
    compactPeriodPathInclusion_eq_pointMap]
  rfl

private theorem diskAffineEval_continuousAt (D : UnbranchedAnalyticDisk b p)
    {t : ℂ} (ht : t ∈ Metric.ball D.center D.radius) :
    ContinuousAt (diskAffineEval D) t := by
  have h : ContinuousOn (diskAffineEval D) (Metric.ball D.center D.radius) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he :
        (Metric.ball D.center D.radius).domRestrict (diskAffineEval D) =
          (unbranchedCoverAffineHomeomorph b p).symm ∘ fun z : Metric.ball D.center D.radius =>
            D.point z z.property := by
      funext z
      exact diskAffineEval_eq_homeomorph_symm D z.property
    rw [he]
    apply (unbranchedCoverAffineHomeomorph b p).symm.continuous.comp
    apply Continuous.subtype_mk
    refine continuous_subtype_val.prodMk ?_
    change Continuous ((Metric.ball D.center D.radius).domRestrict D.root)
    rw [← continuousOn_iff_continuous_domRestrict]
    exact fun x hx => (D.root_analytic x hx).continuousAt.continuousWithinAt
  exact (h t ht).continuousAt (Metric.isOpen_ball.mem_nhds ht)

private theorem contDiffAt_compactPeriodDiskPoint_inChart (D : UnbranchedAnalyticDisk b p)
    {t : ℂ} (ht : t ∈ Metric.ball D.center D.radius) {n : ℕ}
    (e : OpenPartialHomeomorph M (Fin n → ℂ))
    (he : e ∈ IntrinsicSmoothSchemeManifold.schemeRegularAtlas X n)
    (heSource : compactPeriodDiskPoint b p hp D t ∈ e.source) :
    ContDiffAt ℂ ∞ (fun z => e (compactPeriodDiskPoint b p hp D z)) t := by
  obtain ⟨U, hU, f, hf, rfl⟩ := he
  let B := schemeComplexPoints.affineOpenAlgebra X U
  let j := schemeComplexPoints.affineOpenSchemeMap X U hU
  let i := compactPeriodUnbranchedOpenOver b p hp
  let h := diskAffineEval D
  let e := SmoothSchemeManifold.affineChartOnScheme B j f
  have hc : ContinuousAt (compactPeriodDiskPoint b p hp D) t :=
    (schemeComplexPoints.continuous_affinePointMap A i).continuousAt.comp (diskAffineEval_continuousAt b p D ht)
  obtain ⟨y, hy, hyEq⟩ := show _ from heSource
  obtain ⟨a, ha, pull, _hfac, hpoint⟩ :=
    schemeComplexPoints.exists_affineLocalizationTransition A B i j (h t) ⟨y, hyEq⟩
  let v (z : ℂ) (c : B) :=
    h z (IsLocalization.Away.sec a (pull c)).1 /
      (h z a) ^ (IsLocalization.Away.sec a (pull c)).2
  have hEval (z : ℂ) (hz : h z a ≠ 0) (c : B) :
      schemeComplexPoints.affineLocalizationTransition A B a pull ⟨h z, hz⟩ c = v z c :=
    schemeComplexPoints.affineLocalizationTransition_eval A B a pull ⟨h z, hz⟩ c
  have hv (c : B) : AnalyticAt ℂ (fun z => v z c) t :=
    (unbranchedDiskAffineEval_analyticAt D _ ht).div
      ((unbranchedDiskAffineEval_analyticAt D a ht).pow _) (pow_ne_zero _ ha)
  have htSource :
      schemeComplexPoints.affineLocalizationTransition A B a pull ⟨h t, ha⟩ = y :=
    (SmoothSchemeManifold.isOpenEmbedding_affinePointMap B j).injective ((hpoint _).trans hyEq.symm)
  apply contDiffAt_pi.mpr
  intro k
  obtain ⟨g, hg, hcoords⟩ := hf.2
  obtain ⟨c, m, hcoord⟩ := hcoords k
  have hgt : v t g ≠ 0 := by
    rw [← hEval t ha, htSource]
    exact hg y hy
  apply ((hv c).div ((hv g).pow m) (pow_ne_zero m hgt)).contDiffAt.congr_of_eventuallyEq
  have hna : ∀ᶠ z in 𝓝 t, h z a ≠ 0 :=
    (unbranchedDiskAffineEval_analyticAt D a ht).continuousAt.eventually_ne ha
  have hsource : ∀ᶠ z in 𝓝 t, compactPeriodDiskPoint b p hp D z ∈ e.source :=
    hc.eventually (e.open_source.mem_nhds heSource)
  filter_upwards [hsource, hna] with z hz hza
  obtain ⟨y', hy', hzy⟩ := hz
  have hq : schemeComplexPoints.affineLocalizationTransition A B a pull ⟨h z, hza⟩ = y' :=
    (SmoothSchemeManifold.isOpenEmbedding_affinePointMap B j).injective ((hpoint _).trans hzy.symm)
  have hqsource : schemeComplexPoints.affineLocalizationTransition A B a pull ⟨h z, hza⟩ ∈ f.source :=
    hq.symm ▸ hy'
  change e (compactPeriodDiskPoint b p hp D z) k = v z c / v z g ^ m
  rw [compactPeriodDiskPoint, ← hpoint ⟨h z, hza⟩, SmoothSchemeManifold.affineChartOnScheme_apply,
    hcoord _ hqsource, hEval z hza c, hEval z hza g]

/-- The compact point used in a path integral is intrinsically holomorphic
on its chosen sheet of the finite unbranched cover. -/
theorem compactPeriodDiskPoint_contMDiffAt (D : UnbranchedAnalyticDisk b p)
    {t : ℂ} (ht : t ∈ Metric.ball D.center D.radius) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ (compactPeriodDiskPoint b p hp D) t := by
  apply contMDiffAt_iff.mpr
  refine ⟨(schemeComplexPoints.continuous_affinePointMap A
    (compactPeriodUnbranchedOpenOver b p hp)).continuousAt.comp
      (diskAffineEval_continuousAt b p D ht), ?_⟩
  have h := contDiffAt_compactPeriodDiskPoint_inChart b p hp D ht
    (chartAt E (compactPeriodDiskPoint b p hp D t)) (chart_mem_atlas E _)
    (mem_chart_source E _)
  simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.refl_apply,
    Function.comp_def, id_eq, Set.range_id, contDiffWithinAt_univ] using h

#print axioms compactPeriodDiskPoint_eq_pathInclusion
#print axioms compactPeriodDiskPoint_contMDiffAt

end

end MumfordUpstream.CyclicPeriodCompactCurve
