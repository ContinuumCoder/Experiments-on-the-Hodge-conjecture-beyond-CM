import MumfordUpstream.CyclicPeriodAdjacentDeckPairing
import MumfordUpstream.TwoEndpointIntervalIntersection

/-! A circular arc through two specified translated lifts can be
compared with two native rays in the same branch disk. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Set Metric Topology Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalChartMaps.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.ComplexChartOrientation.Cycles
open OAI.AlgebraicTopology.LocalHomology
open scoped Manifold

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev V := compactPeriodVariety b p hp
private abbrev M := (V b p hp).analyticSpace
private abbrev X := schemePointSpace (compactPeriodOver b p hp)
private abbrev dim := (V b p hp).complexDimension

local instance intervalArcNativePointsT2 : T2Space (schemeComplexPoints (compactPeriodOver b p hp)) :=
  compactPeriodPoints_t2Space b p hp

/-- A single transverse endpoint crossing with prescribed deck rays. -/
theorem exists_compactPeriodIntervalEndArc
    (i : IncidenceIndex) (companion lower upper : ℕ)
    (hComp₀ : 0 < companion) (hComp : companion < ramificationIndex b i)
    (θ ψ φ : ℝ) (hθ : θ < 0) (hψ : 0 < ψ) (hθπ : -Real.pi < θ) (hψπ : ψ < Real.pi)
    (hφπ : -Real.pi < φ ∧ φ ≤ Real.pi) (hφ : φ ∉ Icc θ ψ)
    (hPhases : ∀ (k : ℕ) (ρ : ℝ),
      intervalBranchRay (ramificationIndex b i) (k+2*lower) ρ =
        intervalBranchRay (ramificationIndex b i) k ρ * unitDirection θ ∧
      intervalBranchRay (ramificationIndex b i) (k+2*upper) ρ =
        intervalBranchRay (ramificationIndex b i) k ρ * unitDirection ψ ∧
      intervalBranchRay (ramificationIndex b i) (k+2*companion) ρ =
        intervalBranchRay (ramificationIndex b i) k ρ * unitDirection φ)
    (a : TopCat.I ⟶ X b p hp) (σ : ℝ) (hσ : σ ≠ 0)
    (ha : ∀ t : TopCat.I,
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a t) =
        finiteParameterPoint (p i+(t.down.val : ℂ)*σ)) :
    let d := stabilizerDeck b p hp i
    ∃ (r : ℝ) (hr : 0 < r) (u : C(ball (0 : ℂ) r,M b p hp))
      (t : TopCat.I) (g l k : TopCat.I ⟶ TopCat.of (ball (0 : ℂ) r)),
      0 < t.down.val ∧ t.down.val < 1/2 ∧
      let U : TopCat.of (ball (0 : ℂ) r) ⟶ X b p hp := TopCat.ofHom u
      let c := a ≫ d companion
      let A := g ≫ U
      (affineTimePath 0 t.down ≫ (a ≫ d lower) = l ≫ U) ∧
      (affineTimePath 0 t.down ≫ (a ≫ d upper) = k ≫ U) ∧
      l 0 = k 0 ∧ g 0 = l 1 ∧ g 1 = k 1 ∧
      ∃ G : IntervalEndCrossing (M := M b p hp) (dim b p hp) (compactPeriod_complexDimension b p hp) a c A,
        G.P 0 = a t ∧ ∀ w : TopCat.I, A w ∈ range a ∪ range c → A w = G.P 0 := by
  dsimp only
  let d := stabilizerDeck b p hp i
  have ha₀ : schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a 0) =
      finiteParameterPoint (p i) := by simpa using ha 0
  obtain ⟨r,hr,u,hu,hu₀,hProj,hDeck,hUnbranched⟩ :=
    exists_compactPeriod_openBranchDisk_at_point b p hp i (a 0) ha₀
  obtain ⟨A,hA,hPolarA⟩ := exists_compactPeriod_straightLift_polarBox
    b p hp i hr u hu hProj hUnbranched a hu₀.symm σ hσ ha
  obtain ⟨B,s,hB,_,hs,kA',_,_,hBound⟩ :=
    exists_compactPeriodStraightInterval_radius_cut b p hp i hr u hu hProj a hu₀.symm σ hσ ha
  let C := min (min A B) (s/2)
  have hC : 0 < C := lt_min (lt_min hA hB) (half_pos hs)
  let ρ := C/2
  have hρ : 0 < ρ := half_pos hC
  have hρC : ρ < C := half_lt_self hC
  have hρA : ρ < A := hρC.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hρB : ρ < B := hρC.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hρs : ρ < s/2 := hρC.trans_le (min_le_right _ _)
  obtain ⟨hIn,t,hTime,ht,_,hTip,hShort⟩ := hBound ρ hρ hρB
  have htHalf : t.down.val < 1/2 := by
    rw [hTime]
    have hh : ρ/s < (1:ℝ)/2 := (div_lt_iff₀ hs).mpr (by linarith)
    have hRam := ramificationIndex_ge_two b i
    have hlt := pow_lt_pow_left₀ hh (div_nonneg hρ.le hs.le)
      (show ramificationIndex b i ≠ 0 by omega)
    have hle := pow_le_pow_of_le_one (a := (1:ℝ)/2) (by norm_num) (by norm_num)
      (show 1 ≤ ramificationIndex b i by omega)
    exact hlt.trans_le (by simpa using hle)
  obtain ⟨tA,P,R,τ,hR,hPoint,hBox,hAxis,hAvoid,hτ,hτMono,hForward,hBackward,
    ⟨q,hq₀,hqRadius,hq,⟨kA,_,_,hqRay⟩,hPolar⟩,hSrc,_,hOrient⟩ := hPolarA ρ hρ hρA
  rw [hqRadius] at hqRay
  let z₀ := branchRayTip r ρ hIn (ramificationIndex b i) kA
  have hZ₀ : z₀.val = q := hqRay.symm
  have hBox₀ : (0 : ℝ × ℝ) ∈ Icc (-R) R ×ˢ Icc (-R) R :=
    ⟨⟨neg_nonpos.mpr hR.le,hR.le⟩,⟨neg_nonpos.mpr hR.le,hR.le⟩⟩
  obtain ⟨hMem,hAt⟩ := hPolar 0 hBox₀
  have htA : a tA = u z₀ := hPoint.symm.trans (hAt.trans (congrArg u (Subtype.ext (by
    change q*Complex.exp ((0 : ℂ)+(0 : ℂ)*Complex.I) = z₀.val
    simp [hZ₀]))))
  have htEq : tA = t := compactPeriod_straightLift_circle_uniqueTime b p hp i u hProj a σ hσ ha
    tA t z₀ (branchRayTip r ρ hIn (ramificationIndex b i) kA') htA hTip (by
      rw [hZ₀,hqRadius]
      change ρ = ‖intervalBranchRay (ramificationIndex b i) kA' ρ‖
      rw [norm_intervalBranchRay,abs_of_pos hρ])
  subst tA
  let U : TopCat.of (ball (0 : ℂ) r) ⟶ X b p hp := TopCat.ofHom u
  let Z (n : ℕ) := branchRayTip r ρ hIn (ramificationIndex b i) (kA+2*n)
  have hRot (n : ℕ) : (a ≫ d n) t = u (Z n) := by
    change d n (a t) = _
    rw [htA]
    exact compactPeriodPositiveDeckStabilizerPower_rayTip b p hp i hIn u hDeck n kA
  have hRange (n : ℕ) (w : TopCat.I) (hw : w.down.val ≤ t.down.val) :
      (a ≫ d n) w ∈ range u := by
    obtain ⟨z,hz⟩ := hShort w hw
    let e := stabilizerScalar b i n
    have hE : e^ramificationIndex b i = 1 := stabilizerScalar_pow_local b i n
    have hN : ‖e‖ = 1 := by
      change ‖positivePrimitiveDeckRoot b^(branchExponent b i*n)‖ = 1
      rw [norm_pow,(positivePrimitiveDeckRoot_isPrimitive b).norm'_eq_one b.coverDegree_ne_zero,one_pow]
    exact ⟨finiteBranchDiskRotate e hN z,
      (hDeck e hE hN z).symm.trans (congrArg (d n : X b p hp → X b p hp) hz)⟩
  obtain ⟨l,hl,hL₀,hL₁⟩ := compactPeriod_radius_cut_chart_path U hu (a ≫ d lower) t (hRange lower)
  obtain ⟨k,hk,hK₀,hK₁⟩ := compactPeriod_radius_cut_chart_path U hu (a ≫ d upper) t (hRange upper)
  have hStart (n : ℕ) : (a ≫ d n) 0 = a 0 :=
    (compactPeriodPositiveDeckPower_fixes_branch_iff b p hp i (a 0) ha₀
      (branchExponent b i*n)).mpr (dvd_mul_right _ _)
  have hLK : l 0 = k 0 := hu.injective ((hL₀.trans (hStart lower)).trans (hK₀.trans (hStart upper)).symm)
  let g := branchDiskCircleArc (X := TopCat.of (ball (0 : ℂ) r))
    (ContinuousMap.id _) q hq θ ψ
  let A := branchDiskCircleArc (X := X b p hp) u q hq θ ψ
  have hArc : g ≫ U = A := by
    apply TopCat.ext
    intro w
    obtain ⟨_,h₀⟩ := branchDiskCircleArc_angle (X := TopCat.of (ball (0 : ℂ) r))
      (ContinuousMap.id _) q hq θ ψ w
    obtain ⟨_,h₁⟩ := branchDiskCircleArc_angle (X := X b p hp) u q hq θ ψ w
    change u (g w) = A w
    rw [h₀,h₁]
    rfl
  obtain ⟨hQ₃,hQ₁,hQ₂⟩ := hPhases kA ρ
  have hZ (n : ℕ) (v : ℝ) (h : intervalBranchRay (ramificationIndex b i) (kA+2*n) ρ =
      intervalBranchRay (ramificationIndex b i) kA ρ * unitDirection v) :
      (Z n).val = q*unitDirection v := by
    change intervalBranchRay (ramificationIndex b i) (kA+2*n) ρ = _
    simpa only [hqRay] using h
  have hg₀ : g 0 = l 1 := by
    have h₀ := hu.injective (hL₁.trans (hRot lower))
    obtain ⟨_,he⟩ := branchDiskCircleArc_angle (X := TopCat.of (ball (0 : ℂ) r))
      (ContinuousMap.id _) q hq θ ψ 0
    rw [h₀]
    apply Subtype.ext
    rw [he]
    change q * unitDirection (coordinateIntervalPath θ ψ 0) = _
    rw [coordinateIntervalPath_zero,hZ lower θ hQ₃]
  have hg₁ : g 1 = k 1 := by
    have h₁ := hu.injective (hK₁.trans (hRot upper))
    obtain ⟨_,he⟩ := branchDiskCircleArc_angle (X := TopCat.of (ball (0 : ℂ) r))
      (ContinuousMap.id _) q hq θ ψ 1
    rw [h₁]
    apply Subtype.ext
    rw [he]
    change q * unitDirection (coordinateIntervalPath θ ψ 1) = _
    rw [coordinateIntervalPath_one,hZ upper ψ hQ₁]
  refine ⟨r,hr,u,t,g,l,k,ht,htHalf,hl,hk,hLK,hg₀,hg₁,?_⟩
  have hOri : (openPartialLocalHomologyIsoTo
      (X := TopCat.of TransverseSquareOrientation.RealPlane) (Y := TopCat.of (M b p hp))
      (planeCoordinates.toOpenPartialHomeomorph.trans P) 0 (P 0) hSrc rfl 2).hom
      (FundamentalClass.Singular.standardLocalClass ℤ 2) =
        polarBoxOrientationScale • cast
          (congrArg (fun n => ↥(localSingularHomology (TopCat.of (M b p hp)) (P 0) n))
            (congrArg (2 * ·) (compactPeriod_complexDimension b p hp)))
          (complexCanonicalLocalClass (p := dim b p hp) (show M b p hp from P 0)) := by
    let H (y : M b p hp) (hY : P 0 = y) : Prop :=
      (openPartialLocalHomologyIsoTo (X := TopCat.of TransverseSquareOrientation.RealPlane)
        (Y := TopCat.of (M b p hp)) (planeCoordinates.toOpenPartialHomeomorph.trans P) 0 y
        hSrc hY 2).hom (FundamentalClass.Singular.standardLocalClass ℤ 2) =
      polarBoxOrientationScale • cast
        (congrArg (fun n => ↥(localSingularHomology (TopCat.of (M b p hp)) y n))
          (congrArg (2 * ·) (compactPeriod_complexDimension b p hp)))
        (complexCanonicalLocalClass (p := dim b p hp) y)
    have hEq (y : M b p hp) (hY : P 0 = y) : H y hY → H (P 0) rfl := by
      cases hY
      exact id
    exact hEq (a t) hPoint hOrient
  have hNeg : stabilizerScalar b i companion ≠ 1 :=
    stabilizerScalar_step_ne_one b i companion hComp₀ hComp
  have hNo (w : TopCat.I) : (a ≫ d companion) w ∉ P '' (Icc (-R) R ×ˢ Icc (-R) R) :=
    hAvoid (stabilizerScalar b i companion) _ hNeg w
  let G : IntervalEndCrossing (M := M b p hp) (dim b p hp) (compactPeriod_complexDimension b p hp)
      a (a ≫ d companion) (g ≫ U) := ⟨P,R,hR,hBox,hSrc,hOri,hAxis,hNo,τ,hτ,hτMono,hForward,hBackward,
      r,u,hu.injective,q,hq₀,hq,hPolar,θ,ψ,hθ,hψ,hθπ,hψπ,hArc⟩
  refine ⟨G,hPoint,?_⟩
  have hc (w : TopCat.I) : schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
      ((a ≫ d companion) w) = finiteParameterPoint (p i+(w.down.val : ℂ)*σ) :=
    (compactPeriodDeckPoint_projection b p hp _ _ (a w)).trans (ha w)
  intro w hw
  let e := congrArg (fun f : TopCat.I ⟶ X b p hp => f w) hArc
  have hw' : A w ∈ range a ∪ range (a ≫ d companion) := e ▸ hw
  change (g ≫ U) w = P 0
  exact e.trans ((compactPeriod_adjacentCircle_contacts b p hp i u hu.injective hProj a (a ≫ d companion)
    σ hσ ha hc t t z₀ (Z companion) htA (hRot companion) q hq₀ hq hZ₀ θ ψ φ (hθ.trans hψ).le hθπ hψπ
    hφπ hφ (hZ companion φ hQ₂) w hw').trans hPoint.symm)

#print axioms exists_compactPeriodIntervalEndArc

end

end MumfordUpstream.CyclicPeriodCompactCurve
