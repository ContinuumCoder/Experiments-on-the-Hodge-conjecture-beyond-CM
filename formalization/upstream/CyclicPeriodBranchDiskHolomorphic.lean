import MumfordUpstream.CyclicPeriodOpenBranchDisk
import MumfordUpstream.CyclicPeriodHolomorphicSheet
import MumfordUpstream.CyclicPeriodDiskSubdivision
import MumfordUpstream.CyclicPeriodDimension
import OAI.Analysis.StrictMeans.DiskAutomorphisms

/-! A noncentral point of the actual finite branch disk has the
holomorphic germ supplied by the original analytic sheet and the
polynomial branch parameter. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Filter Metric Set Topology Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped ContDiff Manifold

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

local notation "X" => (compactPeriodOver b p hp)
local notation "M" => (schemeComplexPoints X)
local notation "E" => (RegularSmoothness.NativeModel X)

local instance : IsIntegral (X).left := compactPeriodCurve_isIntegral b p hp
local instance : Smooth (X).hom := by
  cases b
  · exact compactGaussianStructureMap_smooth p hp
  · exact compactEisensteinStructureMap_smooth p hp

/-- The branch-disk map, extended arbitrarily off its source for statements
about its germ at a point of the disk. -/
def compactPeriodBranchDiskGerm {r : ℝ} (u : C(ball (0 : ℂ) r, M))
    (s : ball (0 : ℂ) r) (z : ℂ) : M := by
  classical
  exact if hz : z ∈ ball (0 : ℂ) r then u ⟨z,hz⟩ else u s

/-- The native branch disk is intrinsically holomorphic at each point
that lies over its unbranched sheet. -/
theorem compactPeriodBranchDisk_contMDiffAt
    (i : IncidenceIndex) {r : ℝ} (u : C(ball (0 : ℂ) r, M))
    (hu : ∀ s : ball (0 : ℂ) r,
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (u s) =
        finiteParameterPoint (branchParameter b p i s.val))
    (s : ball (0 : ℂ) r) (x : unbranchedCover b p)
    (hx : u s = compactPeriodPathInclusion b p hp x) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ (compactPeriodBranchDiskGerm b p hp u s) s.val := by
  classical
  obtain ⟨D,hD⟩ := exists_unbranchedAnalyticDisk_through b p x
  let π := schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
  let j := compactPeriodPathInclusion b p hp
  let t := branchParameter b p i
  let g := compactPeriodBranchDiskGerm b p hp u s
  have hgv (z : ball (0 : ℂ) r) : g z.val = u z := dite_eq_left z.property
  have ht₀ : D.center = t s.val := by
    have h₁ : π (u s) = finiteParameterPoint x.val.1 := by
      rw [hx]
      exact compactPeriodProjection_pathInclusion b p hp x
    exact (congrArg (fun y : unbranchedCover b p => y.val.1) hD).trans
      (finiteParameterPoint_injective (h₁.symm.trans (hu s)))
  have ht : t s.val ∈ ball D.center D.radius := ht₀ ▸ mem_ball_self D.radius_pos
  have hg : ContinuousOn g (ball (0 : ℂ) r) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact u.continuous.congr (fun z => (hgv z).symm)
  have hgc : ContinuousAt g s.val := (hg _ s.property).continuousAt (isOpen_ball.mem_nhds s.property)
  have hW : IsOpen (j '' D.sheet) :=
    (compactPeriodPathInclusion_isOpenEmbedding b p hp).isOpenMap D.sheet D.isOpen_sheet
  have hxD : x ∈ D.sheet := by
    rw [← hD]
    exact ⟨mem_ball_self D.radius_pos,rfl⟩
  have hsNear : ∀ᶠ z in 𝓝 s.val, g z ∈ j '' D.sheet := hgc.eventually
    (hW.mem_nhds (by rw [hgv s,hx]; exact ⟨x,hxD,rfl⟩))
  have htA : AnalyticAt ℂ t s.val := analyticAt_const.add (analyticAt_id.pow _)
  have hF := (compactPeriodDiskPoint_contMDiffAt b p hp D ht).comp s.val
    htA.contDiffAt.contMDiffAt
  apply hF.congr_of_eventuallyEq
  filter_upwards [isOpen_ball.mem_nhds s.property, hsNear] with z hz hNear
  obtain ⟨y,hy,he⟩ := hNear
  have he' : j y = u ⟨z,hz⟩ := he.trans (hgv ⟨z,hz⟩)
  have hyparam : y.val.1 = t z := finiteParameterPoint_injective (by
    rw [← compactPeriodProjection_pathInclusion b p hp y]
    exact (congrArg π he').trans (hu ⟨z,hz⟩))
  have hzD : t z ∈ ball D.center D.radius := hyparam ▸ hy.1
  have hyD : D.point (t z) hzD = y := by
    apply Subtype.ext
    exact Prod.ext hyparam.symm ((congrArg D.root hyparam).symm.trans hy.2.symm)
  change g z = compactPeriodDiskPoint b p hp D (t z)
  rw [compactPeriodDiskPoint_eq_pathInclusion b p hp D hzD,hyD]
  exact he.symm

/-- In the native complex atlas, the branch coordinate is univalent with
a nonzero derivative at every noncentral point. -/
theorem compactPeriodBranchDisk_hasDerivAt_nativeChart
    (i : IncidenceIndex) {r : ℝ} (u : C(ball (0 : ℂ) r, M))
    (hOpen : IsOpenEmbedding u)
    (hu : ∀ s : ball (0 : ℂ) r,
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (u s) =
        finiteParameterPoint (branchParameter b p i s.val))
    (hUnbranched : ∀ s : ball (0 : ℂ) r, s.val ≠ 0 → ∃ x : unbranchedCover b p,
      u s = compactPeriodPathInclusion b p hp x)
    (s : ball (0 : ℂ) r) (hs : s.val ≠ 0) :
    ∃ (e : E ≃L[ℂ] ℂ) (a : ℂ), a ≠ 0 ∧
      HasDerivAt (fun z => e (chartAt E (u s) (compactPeriodBranchDiskGerm b p hp u s z))) a s.val := by
  let n := OAI.AlgebraicGeometry.Betti.AffineDimension.Realization.functionFieldDifferentialDimension (X).hom
  have hn : n = 1 := compactPeriod_functionFieldDifferentialDimension b p hp
  letI : Unique (Fin n) := hn.symm ▸ (inferInstance : Unique (Fin 1))
  let e : E ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin n) ℂ ℂ
  let g := compactPeriodBranchDiskGerm b p hp u s
  let c := chartAt E (u s)
  let F := fun z : ℂ => e (c (g z))
  let D := ball (0 : ℂ) r ∩ ({0} : Set ℂ)ᶜ
  let U := D ∩ g ⁻¹' c.source
  have hg (z : ball (0 : ℂ) r) : g z.val = u z := dite_eq_left z.property
  have hgc : ContinuousOn g (ball (0 : ℂ) r) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact u.continuous.congr (fun z => (hg z).symm)
  have hD : IsOpen D := isOpen_ball.inter isOpen_compl_singleton
  have hU : IsOpen U := (hgc.mono (Set.inter_subset_left : D ⊆ ball (0 : ℂ) r)).isOpen_inter_preimage
    hD c.open_source
  have hsU : s.val ∈ U := by
    refine ⟨⟨s.property,hs⟩,?_⟩
    change g s.val ∈ c.source
    rw [hg s]
    exact mem_chart_source E _
  have hI : Set.InjOn F U := by
    intro z hz w hw heq
    have hEq := c.injOn hz.2 hw.2 (e.injective heq)
    have hz₀ : g z = u ⟨z,hz.1.1⟩ := hg ⟨z,hz.1.1⟩
    have hw₀ : g w = u ⟨w,hw.1.1⟩ := hg ⟨w,hw.1.1⟩
    exact congrArg Subtype.val (hOpen.injective (hz₀.symm.trans (hEq.trans hw₀)))
  have hF : DifferentiableOn ℂ F U := by
    intro z hz
    obtain ⟨x,hx⟩ := hUnbranched ⟨z,hz.1.1⟩ hz.1.2
    have hSm := compactPeriodBranchDisk_contMDiffAt b p hp i u hu ⟨z,hz.1.1⟩ x hx
    have hg_eq : g =ᶠ[𝓝 z] compactPeriodBranchDiskGerm b p hp u ⟨z,hz.1.1⟩ := by
      filter_upwards [isOpen_ball.mem_nhds hz.1.1] with y hy
      exact (hg ⟨y,hy⟩).trans
        (show compactPeriodBranchDiskGerm b p hp u ⟨z,hz.1.1⟩ y = u ⟨y,hy⟩ from dite_eq_left hy).symm
    have hM : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ g z := hSm.congr_of_eventuallyEq hg_eq
    have hc : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ c (g z) :=
      contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hz.2)
    have he : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ e (c (g z)) :=
      (e.contDiff.contMDiff).contMDiffAt
    have hCont : ContDiffAt ℂ ∞ F z := contMDiffAt_iff_contDiffAt.mp (he.comp z (hc.comp z hM))
    exact (hCont.differentiableAt (by simp)).differentiableWithinAt
  let a := deriv F s.val
  refine ⟨e,a,?_,((hF s.val hsU).differentiableAt (hU.mem_nhds hsU)).hasDerivAt⟩
  exact OAI.StrictInverseFirstPower.deriv_ne_zero_of_injOn hU hsU hI hF

#print axioms compactPeriodBranchDisk_contMDiffAt
#print axioms compactPeriodBranchDisk_hasDerivAt_nativeChart

end

end MumfordUpstream.CyclicPeriodCompactCurve
