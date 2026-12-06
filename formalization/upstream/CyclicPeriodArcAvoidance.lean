import MumfordUpstream.AdjacentIntervalNoCrossing
import MumfordUpstream.CyclicPeriodAdjacentContact
import MumfordUpstream.CyclicPeriodBranchRadiusCut
import MumfordUpstream.CyclicPeriodNativeIntervalIntersection

/-! A circular replacement lying between the selected first rays
computes a zero ordinary intersection on the native curve. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Metric Set Topology Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev X := schemePointSpace (compactPeriodOver b p hp)
private abbrev M := (compactPeriodVariety b p hp).analyticSpace

theorem arcTip_assemble {Y : TopCat.{0}} {r : ℝ}
    (u : C(ball (0 : ℂ) r,Y)) (q : ℂ) (hq : ‖q‖ < r) (θ ψ : ℝ) :
    branchDiskCircleArc (X := TopCat.of (ball (0 : ℂ) r)) (ContinuousMap.id _) q hq θ ψ ≫
      TopCat.ofHom u = branchDiskCircleArc (X := Y) u q hq θ ψ := by
  apply TopCat.ext
  intro w
  obtain ⟨_,h₀⟩ := branchDiskCircleArc_angle (X := TopCat.of (ball (0 : ℂ) r))
    (ContinuousMap.id _) q hq θ ψ w
  obtain ⟨_,h₁⟩ := branchDiskCircleArc_angle (X := Y) u q hq θ ψ w
  change u (branchDiskCircleArc (X := TopCat.of (ball (0 : ℂ) r))
    (ContinuousMap.id _) q hq θ ψ w) = branchDiskCircleArc (X := Y) u q hq θ ψ w
  rw [h₀,h₁]
  rfl

theorem compactPeriod_arc_avoids_one_straight_lift
    (i : IncidenceIndex) {r : ℝ} (u : C(ball (0 : ℂ) r,M b p hp)) (hu : Function.Injective u)
    (hProj : ∀ z : ball (0 : ℂ) r,
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (u z) =
          finiteParameterPoint (branchParameter b p i z.val))
    (a : TopCat.I ⟶ X b p hp) (σ : ℝ) (hσ : σ ≠ 0)
    (ha : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a t) =
      finiteParameterPoint (p i+(t.down.val : ℂ)*σ))
    (v : TopCat.I) (z : ball (0 : ℂ) r) (hz : a v = u z)
    (q : ℂ) (hq₀ : q ≠ 0) (hq : ‖q‖ < r)
    (θ ψ φ : ℝ) (hθψ : θ ≤ ψ) (hθπ : -Real.pi < θ) (hψπ : ψ < Real.pi)
    (hφπ : -Real.pi < φ ∧ φ ≤ Real.pi) (hφ : φ ∉ Icc θ ψ)
    (hZ : z.val = q*unitDirection φ) :
    Disjoint (range a) (range (branchDiskCircleArc (X := X b p hp) u q hq θ ψ)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨s,rfl⟩ ⟨w,hw⟩
  obtain ⟨hW,hVal⟩ := branchDiskCircleArc_angle (X := X b p hp) u q hq θ ψ w
  let z' : ball (0 : ℂ) r := ⟨q*unitDirection (coordinateIntervalPath θ ψ w),hW⟩
  have hN : ‖z'.val‖ = ‖z.val‖ := by
    change ‖q*unitDirection (coordinateIntervalPath θ ψ w)‖ = ‖z.val‖
    rw [hZ]
    simp [norm_mul,unitDirection,Complex.norm_exp_ofReal_mul_I]
  have he := compactPeriod_straightLift_circle_uniqueTime b p hp i u hProj a σ hσ ha
    s v z' z (hw.symm.trans hVal) hz hN
  have hNo := branchDiskCircleArc_excludes_phase (X := X b p hp)
    u hu q hq₀ hq θ ψ φ hθψ hθπ hψπ hφπ hφ z hZ
  exact hNo ⟨w,hw.trans ((congrArg a he).trans hz)⟩

/-- A branch circle with its two endpoints on the second difference
and avoiding both first tips gives zero pairing. The hypotheses are
actual branch-chart arguments and literal cut times. -/
theorem compactPeriodCurveIntersection_adjacent_avoiding_arc
    (i : IncidenceIndex) (a c l k : TopCat.I ⟶ X b p hp)
    (h₀ : c 0 = a 0) (h₁ : c 1 = a 1) (g₀ : k 0 = l 0) (g₁ : k 1 = l 1)
    (σ η : ℝ) (hσ : 0 < σ) (hη : η < 0)
    (ha : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a t) =
      finiteParameterPoint (p i+(t.down.val : ℂ)*σ))
    (hc : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (c t) =
      finiteParameterPoint (p i+(t.down.val : ℂ)*σ))
    (hl : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (l t) =
      finiteParameterPoint (p i+(t.down.val : ℂ)*η))
    (hk : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (k t) =
      finiteParameterPoint (p i+(t.down.val : ℂ)*η))
    {r : ℝ} (hr : 0 < r) (u : C(ball (0 : ℂ) r,M b p hp)) (hu : IsOpenEmbedding u)
    (hProj : ∀ z : ball (0 : ℂ) r,
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (u z) =
          finiteParameterPoint (branchParameter b p i z.val))
    (q : ℂ) (hq₀ : q ≠ 0) (hq : ‖q‖ < r)
    (θ ψ φ χ : ℝ) (hθψ : θ ≤ ψ) (hθπ : -Real.pi < θ) (hψπ : ψ < Real.pi)
    (hφπ : -Real.pi < φ ∧ φ ≤ Real.pi) (hχπ : -Real.pi < χ ∧ χ ≤ Real.pi)
    (hφ : φ ∉ Icc θ ψ) (hχ : χ ∉ Icc θ ψ)
    (ta tc tl tk : TopCat.I) (hTL : 0 < tl.down.val) (hTK : 0 < tk.down.val)
    (za zc zl zk : ball (0 : ℂ) r)
    (hZa : za.val = q*unitDirection φ) (hZc : zc.val = q*unitDirection χ)
    (hZl : zl.val = q*unitDirection θ) (hZk : zk.val = q*unitDirection ψ)
    (hTa : a ta = u za) (hTc : c tc = u zc) (hTl : l tl = u zl) (hTk : k tk = u zk)
    (hShortL : ∀ t : TopCat.I, t.down.val ≤ tl.down.val → l t ∈ range u)
    (hShortK : ∀ t : TopCat.I, t.down.val ≤ tk.down.val → k t ∈ range u) :
    compactPeriodCurveIntersection b p hp
      (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c h₀ h₁))
      (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) l k g₀ g₁)) = 0 := by
  let D := TopCat.of (ball (0 : ℂ) r)
  let U : D ⟶ X b p hp := TopCat.ofHom u
  obtain ⟨r₀,hr₀,hrA,hrB⟩ := compactPeriod_radius_cut_chart_path U hu l tl hShortL
  obtain ⟨r₁,hr₁,hsA,hsB⟩ := compactPeriod_radius_cut_chart_path U hu k tk hShortK
  have hStart := hu.injective (hsA.trans (g₀.trans hrA.symm))
  let g := branchDiskCircleArc (X := D) (ContinuousMap.id _) q hq θ ψ
  have hArc : g ≫ U = branchDiskCircleArc (X := X b p hp) u q hq θ ψ :=
    arcTip_assemble (Y := X b p hp) u q hq θ ψ
  have hg₀ : g 0 = r₀ 1 := by
    obtain ⟨_,hVal⟩ := branchDiskCircleArc_angle (X := D) (ContinuousMap.id _) q hq θ ψ 0
    have he : (g 0).val = zl.val := by
      rw [hVal]
      change q*unitDirection (coordinateIntervalPath θ ψ 0) = _
      rw [coordinateIntervalPath_zero,hZl]
    exact (Subtype.ext he).trans (hu.injective (hrB.trans hTl)).symm
  have hg₁ : g 1 = r₁ 1 := by
    obtain ⟨_,hVal⟩ := branchDiskCircleArc_angle (X := D) (ContinuousMap.id _) q hq θ ψ 1
    have he : (g 1).val = zk.val := by
      rw [hVal]
      change q*unitDirection (coordinateIntervalPath θ ψ 1) = _
      rw [coordinateIntervalPath_one,hZk]
    exact (Subtype.ext he).trans (hu.injective (hsB.trans hTk)).symm
  have hArcDis : Disjoint (range a ∪ range c) (range (g ≫ U)) := by
    rw [hArc,disjoint_union_left]
    exact ⟨compactPeriod_arc_avoids_one_straight_lift b p hp i u hu.injective hProj a σ hσ.ne' ha ta za hTa
        q hq₀ hq θ ψ φ hθψ hθπ hψπ hφπ hφ hZa,
      compactPeriod_arc_avoids_one_straight_lift b p hp i u hu.injective hProj c σ hσ.ne' hc tc zc hTc
        q hq₀ hq θ ψ χ hθψ hθπ hψπ hχπ hχ hZc⟩
  let π := schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
  have hTails (v : TopCat.I ⟶ X b p hp)
      (hv : ∀ t : TopCat.I, π (v t) = finiteParameterPoint (p i+(t.down.val : ℂ)*σ)) :
      Disjoint (range v) (range (affineTimePath tk.down 1 ≫ k) ∪ range (affineTimePath tl.down 1 ≫ l)) :=
    disjoint_union_right.mpr
      ⟨disjoint_opposite_real_interval_tail π finiteParameterPoint finiteParameterPoint_injective
        v k (p i) σ η hσ hη hv hk tk.down hTK,
       disjoint_opposite_real_interval_tail π finiteParameterPoint finiteParameterPoint_injective
        v l (p i) σ η hσ hη hv hl tl.down hTL⟩
  let : ContractibleSpace D :=
    (convex_ball (0 : ℂ) r).contractibleSpace ⟨0,mem_ball_self hr⟩
  exact compactCurveIntervalDifference_noCrossing_pairing (M := M b p hp)
    (compactPeriodVariety b p hp).complexDimension (compactPeriod_complexDimension b p hp)
    U a c l k h₀ h₁ g₀ g₁ tl.down tk.down r₀ r₁ g hr₀ hr₁ hStart hg₀ hg₁
      (disjoint_union_left.mpr ⟨hTails a ha,hTails c hc⟩) hArcDis

#print axioms compactPeriodCurveIntersection_adjacent_avoiding_arc

end

end MumfordUpstream.CyclicPeriodCompactCurve
