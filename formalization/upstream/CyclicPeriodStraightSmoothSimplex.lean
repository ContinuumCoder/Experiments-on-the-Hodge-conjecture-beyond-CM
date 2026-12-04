import MumfordUpstream.CyclicPeriodHolomorphicSheet
import MumfordUpstream.CyclicPeriodSheetCocycleComparison
import OAI.AlgebraicTopology.DeRham.Comparison.ManifoldSimplexCube

/-! A lifted straight path in an explicit Kummer sheet is a genuine smooth
singular simplex of the actual compact normalization. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Opposite Set
open Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison
open scoped ContDiff Manifold Simplicial
open scoped OAI.Geometry.Foundations.ConvexStdSimplexMetric.Convexity.StdSimplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

local notation "X" => (compactPeriodOver b p hp)
local notation "M" => (schemeComplexPoints X)
local notation "E" => RegularSmoothness.NativeModel X

local instance : IsIntegral (X).left := compactPeriodCurve_isIntegral b p hp
local instance : Smooth (X).hom := by
  cases b
  · exact compactGaussianStructureMap_smooth p hp
  · exact compactEisensteinStructureMap_smooth p hp

variable (D : UnbranchedAnalyticDisk b p)
variable (x y : Metric.ball D.center D.radius)

/-- The real affine extension of the path's parameter to barycentric coordinates. -/
def compactPeriodStraightParameter (w : Fin 2 → ℝ) : ℂ :=
  (1 - w 1) • x.val + w 1 • y.val

theorem compactPeriodStraightParameter_contDiff :
    ContDiff ℝ ∞ (compactPeriodStraightParameter b p D x y) := by
  unfold compactPeriodStraightParameter
  fun_prop

theorem compactPeriodStraightParameter_mem_ball
    (w : Convexity.StdSimplex ℝ (Fin 2)) :
    compactPeriodStraightParameter b p D x y w ∈ Metric.ball D.center D.radius := by
  let s : TopCat.I.{0} := TopCat.stdSimplexHomeomorphI w
  change (1 - s.down.val) • x.val + s.down.val • y.val ∈ Metric.ball D.center D.radius
  exact (convex_ball D.center D.radius) x.property y.property
    (sub_nonneg.mpr s.down.property.2) s.down.property.1 (sub_add_cancel _ _)

private theorem compactPeriodDiskPoint_real_contMDiffAt
    {t : ℂ} (ht : t ∈ Metric.ball D.center D.radius) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (compactPeriodDiskPoint b p hp D) t := by
  rcases contMDiffAt_iff.mp (compactPeriodDiskPoint_contMDiffAt b p hp D ht) with ⟨hc, hs⟩
  apply contMDiffAt_iff.mpr
  refine ⟨hc, ?_⟩
  have h := hs.restrict_scalars ℝ
  simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, chartAt_self_eq, OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.refl_apply, Function.comp_def, id_eq, Set.range_id] using h

/-- The path lies in a smooth neighbourhood of the closed barycentric simplex. -/
def compactPeriodStraightExtension (w : Fin 2 → ℝ) : M :=
  compactPeriodDiskPoint b p hp D (compactPeriodStraightParameter b p D x y w)

theorem compactPeriodStraightExtension_contMDiffOn :
    ContMDiffOn 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, E) ∞
      (compactPeriodStraightExtension b p hp D x y)
      ((compactPeriodStraightParameter b p D x y) ⁻¹' Metric.ball D.center D.radius) := by
  intro w hw
  exact ((compactPeriodDiskPoint_real_contMDiffAt b p hp D hw).comp w
    (compactPeriodStraightParameter_contDiff b p D x y).contDiffAt.contMDiffAt).contMDiffWithinAt

private abbrev compactPeriodStraightContinuousOneSimplex :=
  TopCat.toSSetObj₁Equiv.symm (D.straightPath x y ≫ compactPeriodPathInclusion b p hp)

private theorem compactPeriodStraightContinuousOneSimplex_apply
    (w : Convexity.StdSimplex ℝ (Fin 2)) :
    compactPeriodStraightExtension b p hp D x y w =
      ((TopCat.of M).toSSetObjEquiv (op ⦋1⦌)
        (compactPeriodStraightContinuousOneSimplex b p hp D x y)) w := by
  let s : TopCat.I.{0} := TopCat.stdSimplexHomeomorphI w
  change compactPeriodDiskPoint b p hp D (compactPeriodStraightParameter b p D x y w) =
    compactPeriodPathInclusion b p hp (D.straightPath x y s)
  rw [compactPeriodDiskPoint_eq_pathInclusion b p hp D (compactPeriodStraightParameter_mem_ball b p D x y w)]
  apply congrArg (compactPeriodPathInclusion b p hp)
  apply Subtype.ext
  rw [UnbranchedAnalyticDisk.straightPath_val]
  rfl

/-- The simplex given by the lifted straight segment in its actual compact curve. -/
def compactPeriodStraightSmoothSimplex :
    (ManifoldSmooth.manifoldSmoothSingularSubcomplex E M).toSSet _⦋1⦌ := by
  let σ := compactPeriodStraightContinuousOneSimplex b p hp D x y
  refine ⟨σ, ?_⟩
  let U := (compactPeriodStraightParameter b p D x y) ⁻¹' Metric.ball D.center D.radius
  refine ⟨compactPeriodStraightExtension b p hp D x y, U,
    Metric.isOpen_ball.preimage (compactPeriodStraightParameter_contDiff b p D x y).continuous, ?_,
    compactPeriodStraightExtension_contMDiffOn b p hp D x y, ?_⟩
  · rintro _ ⟨w, rfl⟩
    exact compactPeriodStraightParameter_mem_ball b p D x y w
  · exact compactPeriodStraightContinuousOneSimplex_apply b p hp D x y

/-- Forgetting smoothness gives exactly the straight-path simplex used by
the verified singular cocycle restriction comparison. -/
theorem compactPeriodStraightSmoothSimplex_forget :
    (ManifoldSmooth.manifoldSmoothInclusion E M).app (op ⦋1⦌)
      (compactPeriodStraightSmoothSimplex b p hp D x y) =
      TopCat.toSSetObj₁Equiv.symm (D.straightPath x y ≫ compactPeriodPathInclusion b p hp) := rfl

/-- In the affine barycentric coordinates the underlying simplex is
literally evaluation of the chosen analytic sheet. -/
theorem compactPeriodStraightSmoothSimplex_apply
    (w : Convexity.StdSimplex ℝ (Fin 2)) :
    ((TopCat.of M).toSSetObjEquiv (op ⦋1⦌)
      (compactPeriodStraightSmoothSimplex b p hp D x y).val) w =
        compactPeriodStraightExtension b p hp D x y w := by
  exact (compactPeriodStraightContinuousOneSimplex_apply b p hp D x y w).symm

/-- The pinned integration cube for this simplex uses the reverse affine time,
with its literal Kummer branch at every point of the closed unit interval. -/
theorem compactPeriodStraightSmoothSimplex_cube_eqOn :
    EqOn (ManifoldSimplexCube.manifoldSimplexCube (compactPeriodStraightSmoothSimplex b p hp D x y))
      (fun v : Fin 1 → ℝ =>
        compactPeriodDiskPoint b p hp D (v 0 • x.val + (1 - v 0) • y.val))
      (StokesF.SingularCubeStokes.unitCube 1) := by
  have h := ManifoldSimplexCube.manifoldSimplexCube_eqOn_extension
    (compactPeriodStraightSmoothSimplex b p hp D x y)
    (compactPeriodStraightExtension b p hp D x y)
    (fun w => (compactPeriodStraightSmoothSimplex_apply b p hp D x y w).symm)
  intro v hv
  refine (h hv).trans ?_
  change compactPeriodDiskPoint b p hp D
      (compactPeriodStraightParameter b p D x y (DuffyCoordinates.Duffy.coordinates 1 v)) = _
  have ht : DuffyCoordinates.Duffy.coordinates 1 v 1 = 1 - v 0 := by
    change (1 - v 0) * 1 = _
    rw [mul_one]
  rw [compactPeriodStraightParameter, ht, sub_sub_cancel]

#print axioms compactPeriodStraightSmoothSimplex_cube_eqOn
#print axioms compactPeriodStraightSmoothSimplex_forget
#print axioms compactPeriodStraightSmoothSimplex_apply

end

end MumfordUpstream.CyclicPeriodCompactCurve
