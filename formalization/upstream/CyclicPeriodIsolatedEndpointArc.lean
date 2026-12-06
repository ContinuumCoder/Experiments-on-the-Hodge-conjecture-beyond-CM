import MumfordUpstream.CyclicPeriodIntervalArcNative

/-! A circle in the other branch disk can be chosen to avoid the
entire closed support of the first interval. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Set Metric Topology Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev X := schemePointSpace (compactPeriodOver b p hp)

/-- A positive disk arc between two deck rays can be made arbitrarily
close to their common endpoint. -/
theorem exists_compactPeriodIntervalEndArc_avoiding_closed
    (i : IncidenceIndex) (step : ℕ) (a : TopCat.I ⟶ X b p hp) (σ : ℝ) (hσ : σ ≠ 0)
    (ha : ∀ t : TopCat.I,
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a t) =
        finiteParameterPoint (p i+(t.down.val : ℂ)*σ))
    (S : Set (X b p hp)) (hS : IsClosed S) (hAvoid : a 0 ∉ S) :
    let d := stabilizerDeck b p hp i
    ∃ (r : ℝ) (hr : 0 < r) (u : C(ball (0 : ℂ) r,X b p hp))
      (t : TopCat.I.{0}) (g l k : TopCat.I ⟶ TopCat.of (ball (0 : ℂ) r)),
      0 < t.down.val ∧ t.down.val < 1/2 ∧
      let U : TopCat.of (ball (0 : ℂ) r) ⟶ X b p hp := TopCat.ofHom u
      (affineTimePath 0 t.down ≫ a = l ≫ U) ∧
      (affineTimePath 0 t.down ≫ (a ≫ d step) = k ≫ U) ∧
      l 0 = k 0 ∧ g 0 = l 1 ∧ g 1 = k 1 ∧
      ∀ w : TopCat.I, (g ≫ U) w ∉ S := by
  dsimp only
  let d := stabilizerDeck b p hp i
  let m := ramificationIndex b i
  have hm := ramificationIndex_ge_two b i
  have ha₀ : schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a 0) =
      finiteParameterPoint (p i) := by simpa using ha 0
  obtain ⟨r,hr,u,hu,hu₀,hProj,hDeck,_⟩ :=
    exists_compactPeriod_openBranchDisk_at_point b p hp i (a 0) ha₀
  let z₀ : ball (0 : ℂ) r := ⟨0,mem_ball_self hr⟩
  have hO : IsOpen (u ⁻¹' Sᶜ) := hS.isOpen_compl.preimage u.continuous
  have hZ : z₀ ∈ u ⁻¹' Sᶜ := by
    change u z₀ ∉ S
    exact fun hz => hAvoid (hu₀ ▸ hz)
  obtain ⟨A,hA,hNear⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hZ)
  obtain ⟨B,s,hB,_,hs,kA,_,_,hCut⟩ :=
    exists_compactPeriodStraightInterval_radius_cut b p hp i hr u hu hProj a hu₀.symm σ hσ ha
  let C := min (min A B) (s/2)
  have hC : 0 < C := lt_min (lt_min hA hB) (half_pos hs)
  let ρ := C/2
  have hρ : 0 < ρ := half_pos hC
  have hρC : ρ < C := half_lt_self hC
  have hρA : ρ < A := hρC.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hρB : ρ < B := hρC.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hρs : ρ < s/2 := hρC.trans_le (min_le_right _ _)
  obtain ⟨hIn,t,hTime,ht,_,hTip,hShort⟩ := hCut ρ hρ hρB
  have htHalf : t.down.val < 1/2 := by
    rw [hTime]
    have hh : ρ/s < (1:ℝ)/2 := (div_lt_iff₀ hs).mpr (by linarith)
    have hlt := pow_lt_pow_left₀ hh (div_nonneg hρ.le hs.le) (show m ≠ 0 by omega)
    have hle := pow_le_pow_of_le_one (a := (1:ℝ)/2) (by norm_num) (by norm_num)
      (show 1 ≤ m by omega)
    exact hlt.trans_le (by simpa using hle)
  let U : TopCat.of (ball (0 : ℂ) r) ⟶ X b p hp := TopCat.ofHom u
  let Z (n : ℕ) := branchRayTip r ρ hIn m (kA+2*n)
  have hRot : (a ≫ d step) t = u (Z step) := by
    change d step (a t) = _
    rw [hTip]
    exact compactPeriodPositiveDeckStabilizerPower_rayTip b p hp i hIn u hDeck step kA
  have hRange (w : TopCat.I) (hw : w.down.val ≤ t.down.val) : (a ≫ d step) w ∈ range u := by
    obtain ⟨z,hz⟩ := hShort w hw
    let e := stabilizerScalar b i step
    have hN : ‖e‖ = 1 := by
      change ‖positivePrimitiveDeckRoot b^(branchExponent b i*step)‖ = 1
      rw [norm_pow,(positivePrimitiveDeckRoot_isPrimitive b).norm'_eq_one b.coverDegree_ne_zero,one_pow]
    exact ⟨finiteBranchDiskRotate e hN z,
      (hDeck e (stabilizerScalar_pow_local b i step) hN z).symm.trans
        (congrArg (d step : X b p hp → X b p hp) hz)⟩
  obtain ⟨l,hl,hL₀,hL₁⟩ := compactPeriod_radius_cut_chart_path U hu a t hShort
  obtain ⟨k,hk,hK₀,hK₁⟩ := compactPeriod_radius_cut_chart_path U hu (a ≫ d step) t hRange
  have hStart : (a ≫ d step) 0 = a 0 :=
    (compactPeriodPositiveDeckPower_fixes_branch_iff b p hp i (a 0) ha₀
      (branchExponent b i*step)).mpr (dvd_mul_right _ _)
  have hLK : l 0 = k 0 := hu.injective (hL₀.trans (hK₀.trans hStart).symm)
  let q := intervalBranchRay m kA ρ
  have hqR : ‖q‖ = ρ := (norm_intervalBranchRay ..).trans (abs_of_pos hρ)
  have hq : ‖q‖ < r := hqR.symm ▸ ((abs_of_pos hρ) ▸ hIn)
  let ψ := ((2*step : ℕ) : ℝ)*Real.pi/m
  let g := branchDiskCircleArc (X := TopCat.of (ball (0 : ℂ) r)) (ContinuousMap.id _) q hq 0 ψ
  have hg₀ : g 0 = l 1 := by
    obtain ⟨_,hValue⟩ := branchDiskCircleArc_angle (X := TopCat.of (ball (0 : ℂ) r))
      (ContinuousMap.id _) q hq 0 ψ 0
    have he : (g 0).val = q := by
      rw [hValue]
      change q*unitDirection (coordinateIntervalPath 0 ψ 0) = _
      rw [coordinateIntervalPath_zero]
      simp [unitDirection]
    exact (Subtype.ext he).trans (hu.injective (hL₁.trans hTip)).symm
  have hg₁ : g 1 = k 1 := by
    obtain ⟨_,hValue⟩ := branchDiskCircleArc_angle (X := TopCat.of (ball (0 : ℂ) r))
      (ContinuousMap.id _) q hq 0 ψ 1
    have he : (g 1).val = (Z step).val := by
      rw [hValue]
      change q*unitDirection (coordinateIntervalPath 0 ψ 1) = intervalBranchRay m (kA+2*step) ρ
      rw [coordinateIntervalPath_one,intervalBranchRay_advance_halfSteps]
    exact (Subtype.ext he).trans (hu.injective (hK₁.trans hRot)).symm
  refine ⟨r,hr,u,t,g,l,k,ht,htHalf,hl,hk,hLK,hg₀,hg₁,?_⟩
  intro w
  apply hNear
  rw [mem_ball,Subtype.dist_eq]
  change dist (g w).val 0 < A
  obtain ⟨_,hw⟩ := branchDiskCircleArc_angle (X := TopCat.of (ball (0 : ℂ) r))
    (ContinuousMap.id _) q hq 0 ψ w
  rw [dist_zero_right,congrArg Subtype.val hw]
  change ‖q*unitDirection (coordinateIntervalPath 0 ψ w)‖ < A
  simpa [norm_mul,unitDirection,Complex.norm_exp_ofReal_mul_I,hqR] using hρA

#print axioms exists_compactPeriodIntervalEndArc_avoiding_closed

end

end MumfordUpstream.CyclicPeriodCompactCurve
