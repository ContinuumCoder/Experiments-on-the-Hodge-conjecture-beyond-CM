import MumfordUpstream.CyclicPeriodAdjacentDeckPairing
import MumfordUpstream.TwoEndpointIntervalIntersection

/-! At a Gaussian branch, the quarter-turns of an actual outgoing
lift can be joined in the branch disk by a single semicircle. -/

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

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev b := CoverType.gaussian
private abbrev V := compactPeriodVariety b p hp
private abbrev M := (V p hp).analyticSpace
private abbrev X := schemePointSpace (compactPeriodOver b p hp)
private abbrev dim := (V p hp).complexDimension

local instance gaussianIntervalEndpointPointsT2 : T2Space (schemeComplexPoints (compactPeriodOver b p hp)) :=
  compactPeriodPoints_t2Space b p hp

theorem gaussian_branchExponent_one (i : IncidenceIndex) : branchExponent b i = 1 := by
  cases i <;> rfl

theorem gaussian_ramificationIndex_four (i : IncidenceIndex) : ramificationIndex b i = 4 := by
  simp [ramificationIndex,gaussian_branchExponent_one,CoverType.coverDegree]

/-- A genuine semicircle in an arbitrarily small native Gaussian
branch disk has exactly one transverse contact with the two
unrotated rays. Its endpoints are on the two actual quarter-turn
lifts, and the preceding short pieces lie in that same disk. -/
theorem exists_gaussianIntervalEndArc
    (i : IncidenceIndex) (a : TopCat.I ⟶ X p hp) (σ : ℝ) (hσ : σ ≠ 0)
    (ha : ∀ t : TopCat.I,
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a t) =
        finiteParameterPoint (p i+(t.down.val : ℂ)*σ)) :
    let d := stabilizerDeck b p hp i
    ∃ (r : ℝ) (hr : 0 < r) (u : C(ball (0 : ℂ) r,M p hp))
      (t : TopCat.I) (g l k : TopCat.I ⟶ TopCat.of (ball (0 : ℂ) r)),
      0 < t.down.val ∧ t.down.val < 1/2 ∧
      let U : TopCat.of (ball (0 : ℂ) r) ⟶ X p hp := TopCat.ofHom u
      let c := a ≫ d 2
      let A := g ≫ U
      (affineTimePath 0 t.down ≫ (a ≫ d 3) = l ≫ U) ∧
      (affineTimePath 0 t.down ≫ (a ≫ d 1) = k ≫ U) ∧
      l 0 = k 0 ∧ g 0 = l 1 ∧ g 1 = k 1 ∧
      ∃ G : IntervalEndCrossing (M := M p hp) (dim p hp) (compactPeriod_complexDimension b p hp) a c A,
        G.P.toFun 0 = a t ∧ ∀ w : TopCat.I, A w ∈ range a ∪ range c → A w = G.P.toFun 0 := by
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
  have hm := gaussian_ramificationIndex_four i
  have htHalf : t.down.val < 1/2 := by
    rw [hTime,hm]
    have hh : ρ/s < (1:ℝ)/2 := (div_lt_iff₀ hs).mpr (by linarith)
    have hlt := pow_lt_pow_left₀ hh (div_nonneg hρ.le hs.le) (by decide : 4 ≠ 0)
    norm_num at hlt
    linarith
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
  let U : TopCat.of (ball (0 : ℂ) r) ⟶ X p hp := TopCat.ofHom u
  let Z (n : ℕ) := branchRayTip r ρ hIn (ramificationIndex b i) (kA+2*n)
  have hRot (n : ℕ) : (a ≫ d n) t = u (Z n) := by
    change d n (a t) = _
    rw [htA]
    exact compactPeriodPositiveDeckStabilizerPower_rayTip b p hp i hIn u hDeck n kA
  have hRange (n : ℕ) (w : TopCat.I) (hw : w.down.val ≤ t.down.val) :
      (a ≫ d n) w ∈ range u := by
    obtain ⟨z,hz⟩ := hShort w hw
    let e := stabilizerScalar b i n
    have hE : e^ramificationIndex b i = 1 := by
      rw [hm]
      change (positivePrimitiveDeckRoot b ^ (branchExponent b i*n)) ^ 4 = 1
      rw [pow_right_comm,show positivePrimitiveDeckRoot b ^ 4 = 1 from
        (positivePrimitiveDeckRoot_isPrimitive b).pow_eq_one,one_pow]
    have hN : ‖e‖ = 1 := by
      change ‖positivePrimitiveDeckRoot b^(branchExponent b i*n)‖ = 1
      rw [norm_pow,(positivePrimitiveDeckRoot_isPrimitive b).norm'_eq_one b.coverDegree_ne_zero,one_pow]
    exact ⟨finiteBranchDiskRotate e hN z,
      (hDeck e hE hN z).symm.trans (congrArg (d n : X p hp → X p hp) hz)⟩
  obtain ⟨l,hl,hL₀,hL₁⟩ := compactPeriod_radius_cut_chart_path U hu (a ≫ d 3) t (hRange 3)
  obtain ⟨k,hk,hK₀,hK₁⟩ := compactPeriod_radius_cut_chart_path U hu (a ≫ d 1) t (hRange 1)
  have hStart (n : ℕ) : (a ≫ d n) 0 = a 0 :=
    (compactPeriodPositiveDeckPower_fixes_branch_iff b p hp i (a 0) ha₀
      (branchExponent b i*n)).mpr (dvd_mul_right _ _)
  have hLK : l 0 = k 0 := hu.injective ((hL₀.trans (hStart 3)).trans (hK₀.trans (hStart 1)).symm)
  let θ := -Real.pi/2
  let ψ := Real.pi/2
  let g := branchDiskCircleArc (X := TopCat.of (ball (0 : ℂ) r))
    (ContinuousMap.id _) q hq θ ψ
  let A := branchDiskCircleArc (X := X p hp) u q hq θ ψ
  have hArc : g ≫ U = A := by
    apply TopCat.ext
    intro w
    obtain ⟨_,h₀⟩ := branchDiskCircleArc_angle (X := TopCat.of (ball (0 : ℂ) r))
      (ContinuousMap.id _) q hq θ ψ w
    obtain ⟨_,h₁⟩ := branchDiskCircleArc_angle (X := X p hp) u q hq θ ψ w
    change u (g w) = A w
    rw [h₀,h₁]
    rfl
  obtain ⟨hQ₃,hQ₁,hQ₂⟩ := gaussian_ray_quarterTurns kA ρ
  have hZ (n : ℕ) (v : ℝ) (h : intervalBranchRay 4 (kA+2*n) ρ =
      intervalBranchRay 4 kA ρ * unitDirection v) :
      (Z n).val = q*unitDirection v := by
    change intervalBranchRay (ramificationIndex b i) (kA+2*n) ρ = _
    rw [hqRay,hm]
    exact h
  have hg₀ : g 0 = l 1 := by
    have h₀ := hu.injective (hL₁.trans (hRot 3))
    obtain ⟨_,he⟩ := branchDiskCircleArc_angle (X := TopCat.of (ball (0 : ℂ) r))
      (ContinuousMap.id _) q hq θ ψ 0
    rw [h₀]
    apply Subtype.ext
    rw [he]
    change q * unitDirection (coordinateIntervalPath θ ψ 0) = _
    rw [coordinateIntervalPath_zero,hZ 3 θ hQ₃]
  have hg₁ : g 1 = k 1 := by
    have h₁ := hu.injective (hK₁.trans (hRot 1))
    obtain ⟨_,he⟩ := branchDiskCircleArc_angle (X := TopCat.of (ball (0 : ℂ) r))
      (ContinuousMap.id _) q hq θ ψ 1
    rw [h₁]
    apply Subtype.ext
    rw [he]
    change q * unitDirection (coordinateIntervalPath θ ψ 1) = _
    rw [coordinateIntervalPath_one,hZ 1 ψ hQ₁]
  refine ⟨r,hr,u,t,g,l,k,ht,htHalf,hl,hk,hLK,hg₀,hg₁,?_⟩
  have hOri : (openPartialLocalHomologyIsoTo
      (X := TopCat.of TransverseSquareOrientation.RealPlane) (Y := TopCat.of (M p hp))
      (planeCoordinates.toOpenPartialHomeomorph.trans P) 0 (P 0) hSrc rfl 2).hom
      (FundamentalClass.Singular.standardLocalClass ℤ 2) =
        polarBoxOrientationScale • cast
          (congrArg (fun n => ↥(localSingularHomology (TopCat.of (M p hp)) (P 0) n))
            (congrArg (2 * ·) (compactPeriod_complexDimension b p hp)))
          (complexCanonicalLocalClass (p := dim p hp) (show M p hp from P 0)) := by
    let H (y : M p hp) (hY : P 0 = y) : Prop :=
      (openPartialLocalHomologyIsoTo (X := TopCat.of TransverseSquareOrientation.RealPlane)
        (Y := TopCat.of (M p hp)) (planeCoordinates.toOpenPartialHomeomorph.trans P) 0 y
        hSrc hY 2).hom (FundamentalClass.Singular.standardLocalClass ℤ 2) =
      polarBoxOrientationScale • cast
        (congrArg (fun n => ↥(localSingularHomology (TopCat.of (M p hp)) y n))
          (congrArg (2 * ·) (compactPeriod_complexDimension b p hp)))
        (complexCanonicalLocalClass (p := dim p hp) y)
    have hEq (y : M p hp) (hY : P 0 = y) : H y hY → H (P 0) rfl := by
      cases hY
      exact id
    exact hEq (a t) hPoint hOrient
  have hNeg : stabilizerScalar b i 2 ≠ 1 := by
    intro h
    have he := (positivePrimitiveDeckRoot_isPrimitive b).dvd_of_pow_eq_one _ h
    norm_num [gaussian_branchExponent_one,CoverType.coverDegree] at he
  have hNo (w : TopCat.I) : (a ≫ d 2) w ∉ P '' (Icc (-R) R ×ˢ Icc (-R) R) :=
    hAvoid (stabilizerScalar b i 2) _ hNeg w
  have hθ : θ < 0 := by dsimp [θ]; linarith [Real.pi_pos]
  have hψ : 0 < ψ := half_pos Real.pi_pos
  have hθπ : -Real.pi < θ := by dsimp [θ]; linarith [Real.pi_pos]
  have hψπ : ψ < Real.pi := half_lt_self Real.pi_pos
  have hφ : Real.pi ∉ Icc θ ψ := fun h => (not_le.mpr hψπ) h.2
  let G : IntervalEndCrossing (M := M p hp) (dim p hp) (compactPeriod_complexDimension b p hp)
      a (a ≫ d 2) (g ≫ U) := ⟨P,R,hR,hBox,hSrc,hOri,hAxis,hNo,τ,hτ,hτMono,hForward,hBackward,
      r,u,hu.injective,q,hq₀,hq,hPolar,θ,ψ,hθ,hψ,hθπ,hψπ,hArc⟩
  refine ⟨G,hPoint,?_⟩
  have hc (w : TopCat.I) : schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
      ((a ≫ d 2) w) = finiteParameterPoint (p i+(w.down.val : ℂ)*σ) :=
    (compactPeriodDeckPoint_projection b p hp _ _ (a w)).trans (ha w)
  intro w hw
  let e := congrArg (fun f : TopCat.I ⟶ X p hp => f w) hArc
  have hw' : A w ∈ range a ∪ range (a ≫ d 2) := e ▸ hw
  change (g ≫ U) w = P 0
  exact e.trans ((compactPeriod_adjacentCircle_contacts b p hp i u hu.injective hProj a (a ≫ d 2)
    σ hσ ha hc t t z₀ (Z 2) htA (hRot 2) q hq₀ hq hZ₀ θ ψ Real.pi (hθ.trans hψ).le hθπ hψπ
    ⟨by linarith [Real.pi_pos],le_rfl⟩ hφ (hZ 2 Real.pi hQ₂) w hw').trans hPoint.symm)

#print axioms exists_gaussianIntervalEndArc

end

end MumfordUpstream.CyclicPeriodCompactCurve
