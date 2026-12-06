import MumfordUpstream.EisensteinAdjacentAvoidanceAngles
import MumfordUpstream.CyclicPeriodArcAvoidance
import MumfordUpstream.EisensteinFirstTranslateDiagonal
import MumfordUpstream.EisensteinDeckPairingNorm

/-! Four geometric placements determine all six ordinary rational
intersections at a fully ramified Eisenstein branch. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Metric Set Topology Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalChartMaps.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.ComplexChartOrientation.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.LocalHomology

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

private abbrev b := CoverType.eisenstein
variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
private abbrev X := schemePointSpace (compactPeriodOver b p hp)
private abbrev M := (compactPeriodVariety b p hp).analyticSpace
private abbrev dim := (compactPeriodVariety b p hp).complexDimension
private abbrev D := compactPeriodPositiveDeck b p hp

private theorem edgeDifference_class_congr {Y : TopCat.{0}} (a c a' c' : TopCat.I ⟶ Y)
    (hA : a = a') (hC : c = c')
    (h₀ : c 0 = a 0) (h₁ : c 1 = a 1) (h₀' : c' 0 = a' 0) (h₁' : c' 1 = a' 1) :
    ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c h₀ h₁) =
      ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a' c' h₀' h₁') := by
  subst a'
  subst c'
  rfl

theorem exists_compactEisenstein_simple_adjacent_profile
    (i : Fin 4) (j k : IncidenceIndex) (σ η : ℝ) (hσ : 0 < σ) (hη : η < 0)
    (hJ : p (.inr i)+(σ : ℂ) = p j) (hK : p (.inr i)+(η : ℂ) = p k)
    (a l : TopCat.I ⟶ X p hp)
    (ha : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a t) =
      finiteParameterPoint (p (.inr i)+(t.down.val : ℂ)*σ))
    (hl : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (l t) =
      finiteParameterPoint (p (.inr i)+(t.down.val : ℂ)*η)) :
    ∃ U : ℕ → ℚ, (∀ n, U (n+6) = U n) ∧
      (∀ n,
        let c := a ≫ D p hp 2
        let l' := l ≫ D p hp n
        let k' := l ≫ D p hp (n+2)
        ∃ (h₀ : c 0 = a 0) (h₁ : c 1 = a 1) (k₀ : k' 0 = l' 0) (k₁ : k' 1 = l' 1),
          U n = compactPeriodCurveIntersection b p hp
            (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c h₀ h₁))
            (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) l' k' k₀ k₁))) ∧
      ∃ n : ℕ,
        U n = polarBoxOrientationScale ∧ U (n+1) = -(polarBoxOrientationScale : ℚ) ∧
        U (n+2) = -(polarBoxOrientationScale : ℚ) ∧ U (n+3) = 0 ∧ U (n+4) = 0 ∧
        U (n+5) = polarBoxOrientationScale := by
  let I : IncidenceIndex := .inr i
  let π := schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
  have hm : ramificationIndex b I = 6 := by
    norm_num [I,b,ramificationIndex,branchExponent,CoverType.coverDegree]
  have hA₀ : π (a 0) = finiteParameterPoint (p I) := by simpa [I] using ha 0
  have hL₀ : π (l 0) = finiteParameterPoint (p I) := by simpa [I] using hl 0
  obtain ⟨r,hr,u,hu,hu₀,huProj,huDeck,huUnbranched⟩ :=
    exists_compactPeriod_openBranchDisk_at_point b p hp I (a 0) hA₀
  have h₀l : l 0 = u ⟨0,mem_ball_self hr⟩ :=
    (compactPeriod_fullRamification_fiber_eq b p hp I hm (l 0) (a 0) hL₀ hA₀).trans hu₀.symm
  obtain ⟨A,hAp,hPolarA⟩ := exists_compactPeriod_straightLift_polarBox b p hp I hr u hu
    huProj huUnbranched a hu₀.symm σ hσ.ne' ha
  obtain ⟨B,_,hBp,_,_,kL,hkL,hParityL,hLCut⟩ :=
    exists_compactPeriodStraightInterval_radius_cut b p hp I hr u hu huProj l h₀l η hη.ne hl
  let ρ := min A B / 2
  have hMin : 0 < min A B := lt_min hAp hBp
  have hρ : 0 < ρ := half_pos hMin
  have hρA : ρ < A := (half_lt_self hMin).trans_le (min_le_left _ _)
  have hρB : ρ < B := (half_lt_self hMin).trans_le (min_le_right _ _)
  obtain ⟨tA,P,R,τ,hR,hPoint,hBox,hAxis,hAvoid,hτ,hτMono,hForward,hBackward,
    ⟨q,hq₀,hqRadius,hq,⟨kA,hkA,hParityA,hqRay⟩,hPolar⟩,hSrc,_,hOrient⟩ := hPolarA ρ hρ hρA
  obtain ⟨hIn,tL,_,htL,_,hTipL,hShortL⟩ := hLCut ρ hρ hρB
  rw [if_pos hσ] at hParityA
  rw [if_neg (not_lt.mpr hη.le)] at hParityL
  obtain ⟨n,hAlign,_,hPlus⟩ := eisenstein_simple_adjacent_ray_placements kA kL
    (by simpa [hm] using hkA) (by simpa [hm] using hkL) hParityA hParityL
  let e := stabilizerDeck b p hp I
  let c := a ≫ e 2
  let L (x : ℕ) := l ≫ e x
  have he (n : ℕ) : e n = D p hp n := by
    have h := (compactPeriodPositiveDeck_of_local b p hp I n).symm
    change e n = D p hp (1*n) at h
    rwa [one_mul] at h
  have hProj (x : X p hp) (n : ℕ) : π (e n x) = π x :=
    compactPeriodDeckPoint_projection b p hp _ _ x
  have hC (v : TopCat.I) : π (c v) = finiteParameterPoint (p I+(v.down.val : ℂ)*σ) :=
    (hProj (a v) 2).trans (ha v)
  have hL (n : ℕ) (v : TopCat.I) : π (L n v) = finiteParameterPoint (p I+(v.down.val : ℂ)*η) :=
    (hProj (l v) n).trans (hl v)
  have hFix (v : IncidenceIndex) (x : X p hp) (hx : π x = finiteParameterPoint (p v)) : e 2 x = x := by
    rw [he]
    exact eisensteinDeck_two_fixes_branch p hp v x hx
  have h₀ : c 0 = a 0 := hFix I _ hA₀
  have h₁ : c 1 = a 1 := hFix j (a 1) ((ha 1).trans (congrArg finiteParameterPoint (by simpa using hJ)))
  have hEnd (n : ℕ) (t : TopCat.I) (v : IncidenceIndex) (ht : π (L n t) = finiteParameterPoint (p v)) :
      L (n+2) t = L n t := by
    change stabilizerDeck b p hp I (n+2) (l t) = e n (l t)
    rw [stabilizerDeck_add]
    exact hFix v _ ht
  have hLStart (n : ℕ) : L (n+2) 0 = L n 0 := hEnd n 0 I (by simpa using hL n 0)
  have hLEnd (n : ℕ) : L (n+2) 1 = L n 1 := hEnd n 1 k (by simpa [I,hK] using hL n 1)
  let z := ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c h₀ h₁)
  let w (n : ℕ) := ChainRepresentatives.chainClass _ 1
    (periodPathsDifference (R := ℚ) (L n) (L (n+2)) (hLStart n) (hLEnd n))
  let H := compactPeriodCurveIntersectionForm b p hp
  let U (n : ℕ) := H z (w n)
  have hLperiod (n : ℕ) : L (n+6) = L n := by
    change l ≫ e (n+6) = l ≫ e n
    rw [he,he]
    exact congrArg (l ≫ ·) ((compactPeriodPositiveDeck_mod b p hp (n+6)).trans
      ((congrArg (D p hp) (by omega : (n+6)%6 = n%6)).trans
        (compactPeriodPositiveDeck_mod b p hp n).symm))
  have hWperiod (n : ℕ) : w (n+6) = w n := by
    apply edgeDifference_class_congr _ _ _ _ (hLperiod n)
    rw [show n+6+2 = n+2+6 by omega,hLperiod]
  have hUperiod (n : ℕ) : U (n+6) = U n := congrArg (H z) (hWperiod n)
  refine ⟨U,hUperiod,?_,n,?_⟩
  · intro n
    have hc : c = a ≫ D p hp 2 := congrArg (a ≫ ·) (he 2)
    have hL' (n : ℕ) : L n = l ≫ D p hp n := congrArg (l ≫ ·) (he n)
    exact ⟨hc ▸ h₀,hc ▸ h₁,(hL' (n+2)) ▸ (hL' n) ▸ (hLStart n),
      (hL' (n+2)) ▸ (hL' n) ▸ (hLEnd n),by
        change H z (w n) = H _ _
        exact congrArg₂ (fun x y => H x y)
          (edgeDifference_class_congr _ _ _ _ rfl hc _ _ _ _)
          (edgeDifference_class_congr _ _ _ _ (hL' n) (hL' (n+2)) _ _ _ _)⟩
  let za := branchRayTip r ρ hIn (ramificationIndex b I) kA
  let zc := branchRayTip r ρ hIn (ramificationIndex b I) (kA+4)
  let T (n : ℕ) := branchRayTip r ρ hIn (ramificationIndex b I) (kL+2*n)
  rw [hqRadius] at hqRay
  have hZa : za.val = q := hqRay.symm
  have hz₀ : (0 : ℝ × ℝ) ∈ Icc (-R) R ×ˢ Icc (-R) R :=
    ⟨⟨neg_nonpos.mpr hR.le,hR.le⟩,⟨neg_nonpos.mpr hR.le,hR.le⟩⟩
  obtain ⟨_,hVal⟩ := hPolar 0 hz₀
  have hTa : a tA = u za := hPoint.symm.trans (hVal.trans (congrArg u (Subtype.ext (by
    change q*Complex.exp ((0 : ℂ)+(0 : ℂ)*Complex.I) = za.val
    simp [hZa]))))
  have hTc : c tA = u zc := by
    change e 2 (a tA) = _
    rw [hTa]
    exact compactPeriodPositiveDeckStabilizerPower_rayTip b p hp I hIn u huDeck 2 kA
  have hT (n : ℕ) : L n tL = u (T n) := by
    change e n (l tL) = _
    rw [hTipL]
    exact compactPeriodPositiveDeckStabilizerPower_rayTip b p hp I hIn u huDeck n kL
  have hRange (s : ℕ) (x : TopCat.I) (hx : x.down.val ≤ tL.down.val) : L s x ∈ range u := by
    obtain ⟨v,hv⟩ := hShortL x hx
    let d := stabilizerScalar b I s
    have hd : ‖d‖ = 1 := by
      change ‖positivePrimitiveDeckRoot b^(branchExponent b I*s)‖ = 1
      rw [norm_pow,(positivePrimitiveDeckRoot_isPrimitive b).norm'_eq_one b.coverDegree_ne_zero,one_pow]
    exact ⟨finiteBranchDiskRotate d hd v,
      (huDeck d (stabilizerScalar_pow_local b I s) hd v).symm.trans (congrArg (e s : X p hp → X p hp) hv)⟩
  have hNoC (x : TopCat.I) : c x ∉ P '' (Icc (-R) R ×ˢ Icc (-R) R) :=
    hAvoid (stabilizerScalar b I 2) _ (stabilizerScalar_step_ne_one b I 2 (by decide) (by omega)) x
  have hZc : zc.val = q*unitDirection (2*Real.pi/3) := by
    change intervalBranchRay (ramificationIndex b I) (kA+4) ρ = _
    rw [intervalBranchRay_advance_halfSteps,← hqRay,hm]
    have hAngle : (((4 : ℕ) : ℝ)*Real.pi/((6 : ℕ) : ℝ)) = 2*Real.pi/3 := by norm_num; ring
    rw [hAngle]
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
    exact hEq (a tA) hPoint hOrient
  have hPositive (x : ℕ) (θ ψ : ℝ) (hθ : θ < 0) (hψ : 0 < ψ)
      (hθπ : -Real.pi < θ) (hψc : ψ < 2*Real.pi/3)
      (hTl : (T x).val = q*unitDirection θ) (hTk : (T (x+2)).val = q*unitDirection ψ) :
      U x = polarBoxOrientationScale := by
    have hψπ : ψ < Real.pi := by linarith [Real.pi_pos]
    have hφπ : -Real.pi < 2*Real.pi/3 ∧ 2*Real.pi/3 ≤ Real.pi := by constructor <;> linarith [Real.pi_pos]
    have hφ : 2*Real.pi/3 ∉ Icc θ ψ := fun h => hψc.not_ge h.2
    exact compactPeriodCurveIntersection_adjacent_singleCrossing b p hp I a c (L x) (L (x+2))
      h₀ h₁ (hLStart x) (hLEnd x) σ η hσ hη ha hC (hL x) (hL (x+2))
      hr u hu huProj q hq₀ hq θ ψ (2*Real.pi/3) hθ hψ hθπ hψπ hφπ hφ
      tA tA tL tL htL htL za zc (T x) (T (x+2)) hZa hZc hTl hTk
      hTa hTc (hT x) (hT (x+2)) (hRange x) (hRange (x+2)) P R hR hBox hPoint hSrc hOri
      hAxis hNoC τ hτ hτMono hForward hBackward hPolar
  have hU0 : U n = polarBoxOrientationScale := by
    apply hPositive n (-(Real.pi/6)) (Real.pi/2)
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
    · change intervalBranchRay (ramificationIndex b I) _ ρ = _
      rw [hqRay,hm]; exact (hPlus ρ).1.1
    · change intervalBranchRay (ramificationIndex b I) _ ρ = _
      rw [hqRay,hm]; exact (hPlus ρ).1.2
  have hU5 : U (n+5) = polarBoxOrientationScale := by
    apply hPositive (n+5) (-(Real.pi/2)) (Real.pi/6)
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
    · change intervalBranchRay (ramificationIndex b I) _ ρ = _
      rw [hqRay,hm]; exact (hPlus ρ).2.1
    · change intervalBranchRay (ramificationIndex b I) _ ρ = _
      rw [hqRay,hm]; exact (hPlus ρ).2.2
  let q' := intervalBranchRay 6 (kA+10) ρ
  have hq'N : ‖q'‖ = ρ := by rw [norm_intervalBranchRay,abs_of_pos hρ]
  have hq'₀ : q' ≠ 0 := norm_pos_iff.mp (hq'N ▸ hρ)
  obtain ⟨hZa',hZc',hZ3,hZ4⟩ := eisenstein_simple_adjacent_avoiding_rays kA kL n hAlign ρ
  have hZero (x : ℕ) (θ ψ : ℝ) (hθψ : θ ≤ ψ) (hθπ : -Real.pi < θ) (hψπ : ψ < Real.pi/3)
      (hTl : (T x).val = q'*unitDirection θ) (hTk : (T (x+2)).val = q'*unitDirection ψ) : U x = 0 := by
    have hφπ : -Real.pi < Real.pi/3 ∧ Real.pi/3 ≤ Real.pi := by constructor <;> linarith [Real.pi_pos]
    have hχπ : -Real.pi < Real.pi ∧ Real.pi ≤ Real.pi := ⟨by linarith [Real.pi_pos],le_rfl⟩
    have hφ : Real.pi/3 ∉ Icc θ ψ := fun h => hψπ.not_ge h.2
    have hχ : Real.pi ∉ Icc θ ψ := fun h => (show ψ < Real.pi by linarith [Real.pi_pos]).not_ge h.2
    exact compactPeriodCurveIntersection_adjacent_avoiding_arc b p hp I a c (L x) (L (x+2))
      h₀ h₁ (hLStart x) (hLEnd x) σ η hσ hη ha hC (hL x) (hL (x+2)) hr u hu huProj q' hq'₀
      (hq'N.trans_lt (le_abs_self ρ |>.trans_lt hIn)) θ ψ (Real.pi/3) Real.pi hθψ hθπ
      (by linarith [Real.pi_pos]) hφπ hχπ hφ hχ
      tA tA tL tL htL htL za zc (T x) (T (x+2))
      (by change intervalBranchRay (ramificationIndex b I) _ ρ = _; rw [hm]; exact hZa')
      (by change intervalBranchRay (ramificationIndex b I) _ ρ = _; rw [hm]; exact hZc')
      hTl hTk hTa hTc (hT x) (hT (x+2)) (hRange x) (hRange (x+2))
  have hU3 : U (n+3) = 0 := by
    apply hZero (n+3) (-(5*Real.pi/6)) (-(Real.pi/6))
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
    · change intervalBranchRay (ramificationIndex b I) _ ρ = _; rw [hm]; exact hZ3.1
    · change intervalBranchRay (ramificationIndex b I) _ ρ = _; rw [hm]; exact hZ3.2
  have hU4 : U (n+4) = 0 := by
    apply hZero (n+4) (-(Real.pi/2)) (Real.pi/6)
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
    · change intervalBranchRay (ramificationIndex b I) _ ρ = _; rw [hm]; exact hZ4.1
    · change intervalBranchRay (ramificationIndex b I) _ ρ = _; rw [hm]; exact hZ4.2
  have hSum (x : ℕ) : U x+U (x+2)+U (x+4) = 0 := by
    have hLast : w (x+4) = ChainRepresentatives.chainClass _ 1
        (periodPathsDifference (R := ℚ) (L (x+4)) (L x)
          ((hLStart (x+2)).trans (hLStart x)).symm ((hLEnd (x+2)).trans (hLEnd x)).symm) := by
      apply edgeDifference_class_congr _ _ _ _ rfl
      rw [show x+4+2 = x+6 by omega,hLperiod]
    have hw : w x+w (x+2)+w (x+4) = 0 := by
      rw [hLast]
      exact periodPathsDifference_cycle_three (L x) (L (x+2)) (L (x+4))
        (hLStart x) (hLEnd x) (hLStart (x+2)) (hLEnd (x+2))
    change H z (w x)+H z (w (x+2))+H z (w (x+4)) = 0
    rw [← map_add,← map_add,hw,map_zero]
  have hU2 : U (n+2) = -(polarBoxOrientationScale : ℚ) := by
    have h := hSum n
    rw [hU0,hU4] at h
    linarith only [h]
  have hU1 : U (n+1) = -(polarBoxOrientationScale : ℚ) := by
    have h := hSum (n+1)
    rw [show n+1+2 = n+3 by omega,show n+1+4=n+5 by omega,hU3,hU5] at h
    linarith only [h]
  exact ⟨hU0,hU1,hU2,hU3,hU4,hU5⟩

#print axioms exists_compactEisenstein_simple_adjacent_profile

end

end MumfordUpstream.CyclicPeriodCompactCurve
