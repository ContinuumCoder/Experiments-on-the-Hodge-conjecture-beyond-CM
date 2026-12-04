import MumfordUpstream.CyclicPeriodAdjacentPairing
import MumfordUpstream.AdjacentRayPhase
import MumfordUpstream.CyclicPeriodStraightLiftPolarBox
import MumfordUpstream.CurveIntersectionBaseChange

/-! The actual adjacent lifts admit a deck alignment that realizes
the single-crossing pairing. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Metric Set Topology Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalChartMaps.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.ComplexChartOrientation.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.LocalHomology
open scoped Manifold

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev X := schemePointSpace (compactPeriodOver b p hp)
private abbrev M := (compactPeriodVariety b p hp).analyticSpace
private abbrev dim := (compactPeriodVariety b p hp).complexDimension

def stabilizerScalar (i : IncidenceIndex) (j : ℕ) : ℂ :=
  positivePrimitiveDeckRoot b ^ (branchExponent b i*j)

theorem stabilizerScalar_pow_local (i : IncidenceIndex) (j : ℕ) :
    (stabilizerScalar b i j) ^ ramificationIndex b i = 1 := by
  rw [stabilizerScalar,← pow_mul,show (branchExponent b i*j)*ramificationIndex b i = b.coverDegree*j by
    rw [← index_mul_branchExponent b i]; ring,pow_mul,(positivePrimitiveDeckRoot_isPrimitive b).pow_eq_one,one_pow]

def stabilizerDeck (i : IncidenceIndex) (j : ℕ) : X b p hp ⟶ X b p hp :=
  compactPeriodDeckPointMap b p hp (stabilizerScalar b i j)
    (branchRotation_coverDegree_eq_one b i (stabilizerScalar_pow_local b i j))

theorem deckPointMap_congr_scalar {u v : ℂ}
    (hu : u^b.coverDegree = 1) (hv : v^b.coverDegree = 1) (h : u = v) :
    compactPeriodDeckPointMap b p hp u hu = compactPeriodDeckPointMap b p hp v hv := by
  subst v
  rfl

private theorem deckPointMap_identity :
    compactPeriodDeckPointMap b p hp 1 (one_pow _) = 𝟙 (X b p hp) := by
  have h : (compactPeriodDeckOver b p hp 1 (one_pow _)).hom = 𝟙 _ := by
    apply CategoryTheory.Over.OverMorphism.ext
    exact congrArg Iso.hom (compactPeriodDeck_one b p hp)
  unfold compactPeriodDeckPointMap
  rw [h]
  exact schemeComplexPointsFunctor.map_id _

theorem stabilizerDeck_add (i : IncidenceIndex) (n k : ℕ) :
    stabilizerDeck b p hp i (n+k) =
      stabilizerDeck b p hp i n ≫ stabilizerDeck b p hp i k := by
  unfold stabilizerDeck
  rw [deckPointMap_comp]
  apply deckPointMap_congr_scalar
  rw [stabilizerScalar,stabilizerScalar,stabilizerScalar,mul_add,pow_add]

theorem stabilizerDeck_zero (i : IncidenceIndex) :
    stabilizerDeck b p hp i 0 = 𝟙 (X b p hp) := by
  unfold stabilizerDeck
  refine (deckPointMap_congr_scalar b p hp _ (one_pow _) ?_).trans
    (deckPointMap_identity b p hp)
  simp [stabilizerScalar]

theorem gaussianStabilizerDeck_four (i : IncidenceIndex) :
    stabilizerDeck .gaussian p hp i 4 = 𝟙 (X .gaussian p hp) := by
  unfold stabilizerDeck
  refine (deckPointMap_congr_scalar .gaussian p hp _ (one_pow _) ?_).trans
    (deckPointMap_identity .gaussian p hp)
  have hExp : branchExponent .gaussian i = 1 := by cases i <;> rfl
  simpa [stabilizerScalar,hExp,CoverType.coverDegree] using
    (positivePrimitiveDeckRoot_isPrimitive .gaussian).pow_eq_one

theorem gaussianStabilizerDeck_eq (i j : IncidenceIndex) (n : ℕ) :
    stabilizerDeck .gaussian p hp i n = stabilizerDeck .gaussian p hp j n := by
  unfold stabilizerDeck
  apply deckPointMap_congr_scalar
  have hExp (i : IncidenceIndex) : branchExponent .gaussian i = 1 := by cases i <;> rfl
  simp [stabilizerScalar,hExp]

private theorem stabilizerDeck_fixes_branch (i j : IncidenceIndex) (k : ℕ)
    (hDiv : branchExponent b j ∣ branchExponent b i*k)
    (x : X b p hp)
    (hx : schemeComplexPoints.map (compactPeriodProjectionOver b p hp) x = finiteParameterPoint (p j)) :
    stabilizerDeck b p hp i k x = x := by
  exact (compactPeriodPositiveDeckPower_fixes_branch_iff b p hp j x hx (branchExponent b i*k)).mpr hDiv

theorem stabilizerScalar_step_ne_one (i : IncidenceIndex) (step : ℕ)
    (hs : 0 < step) (hm : step < ramificationIndex b i) :
    stabilizerScalar b i step ≠ 1 := by
  intro h
  have hN : 0 < branchExponent b i := by
    cases b <;> cases i <;> norm_num [branchExponent,CoverType.firstExponent]
  have he := (positivePrimitiveDeckRoot_isPrimitive b).dvd_of_pow_eq_one _ h
  have hge := Nat.le_of_dvd (Nat.mul_pos hN hs) he
  rw [← index_mul_branchExponent b i] at hge
  have hLT := Nat.mul_lt_mul_of_pos_right hm hN
  rw [Nat.mul_comm step] at hLT
  exact (not_le.mpr hLT) hge

abbrev AdjacentRayPlacement (m step : ℕ) (N : ℕ → Prop) : Prop :=
  ∀ a l : ℕ, a < 2*m → l < 2*m → (-1 : ℂ)^a = 1 → (-1 : ℂ)^l = -1 →
    ∃ (n : ℕ) (θ ψ : ℝ), N n ∧ θ < 0 ∧ 0 < ψ ∧ -Real.pi < θ ∧
      ψ < ((2*step : ℕ) : ℝ)*Real.pi/m ∧
      ∀ r : ℝ, intervalBranchRay m (l+2*n) r = intervalBranchRay m a r * unitDirection θ ∧
        intervalBranchRay m (l+2*(n+step)) r = intervalBranchRay m a r * unitDirection ψ

theorem usualAdjacentRayPlacement (m step : ℕ) (hStep : 0 < step) (hm : 2*step ≤ m) :
    AdjacentRayPlacement m step (fun _ => True) := by
  intro a l ha hl haEven hlOdd
  obtain ⟨n,hn₀,hn₁⟩ := adjacent_stabilizer_alignment m a l (by omega) ha hl haEven hlOdd
  obtain ⟨hθ,hψ,hθπ,_,hφπ,hφ⟩ := adjacent_phase_bounds_steps m step hStep hm
  refine ⟨n,_,_,trivial,hθ,hψ,hθπ,?_,fun r => ⟨?_,?_⟩⟩
  · have hCast : ((2*step-1 : ℕ) : ℝ) < ((2*step : ℕ) : ℝ) := by
      exact_mod_cast (show 2*step-1 < 2*step by omega)
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hCast Real.pi_pos)
      (Nat.cast_pos.mpr (by omega))
  · exact (adjacent_aligned_ray_phases m a l n (by omega) hn₀ hn₁ r).1
  · exact adjacent_aligned_upper_ray_steps m a l n step (by omega) hStep hn₀ r

/-- Starting from two actual adjacent lifted intervals and one common
open branch chart, the positive deck action produces an adjacent
rational pairing with exactly one crossing. No choice of the angular
alignment or of the radius enters the statement. -/
theorem exists_compactPeriod_adjacent_deck_pairing_of_placement
    (i j k : IncidenceIndex) (step : ℕ) (hStep : 0 < step) (hm : 2*step ≤ ramificationIndex b i)
    (hDivJ : branchExponent b j ∣ branchExponent b i*step)
    (hDivK : branchExponent b k ∣ branchExponent b i*step)
    (σ η : ℝ) (hσ : 0 < σ) (hη : η < 0)
    (hJ : p i+(σ : ℂ) = p j) (hK : p i+(η : ℂ) = p k)
    (a l : TopCat.I ⟶ X b p hp)
    (hA : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a t) =
      finiteParameterPoint (p i+(t.down.val : ℂ)*σ))
    (hL : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (l t) =
      finiteParameterPoint (p i+(t.down.val : ℂ)*η))
    (N : ℕ → Prop) (hSelect : AdjacentRayPlacement (ramificationIndex b i) step N)
    {r : ℝ} (hr : 0 < r) (u : C(ball (0 : ℂ) r,M b p hp)) (hu : IsOpenEmbedding u)
    (huProj : ∀ z : ball (0 : ℂ) r,
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (u z) =
        finiteParameterPoint (branchParameter b p i z.val))
    (huDeck : ∀ (z : ℂ) (hz : z ^ ramificationIndex b i = 1) (hn : ‖z‖ = 1)
      (s : ball (0 : ℂ) r), schemeComplexPoints.map
        (compactPeriodDeckOver b p hp z (branchRotation_coverDegree_eq_one b i hz)).hom (u s) =
          u (finiteBranchDiskRotate z hn s))
    (huUnbranched : ∀ z : ball (0 : ℂ) r, z.val ≠ 0 → ∃ x : unbranchedCover b p,
      u z = compactPeriodPathInclusion b p hp x)
    (ha₀ : a 0 = u ⟨0,mem_ball_self hr⟩) (hl₀ : l 0 = u ⟨0,mem_ball_self hr⟩) :
    ∃ n : ℕ, N n ∧
      let c := a ≫ stabilizerDeck b p hp i step
      let l' := l ≫ stabilizerDeck b p hp i n
      let k' := l ≫ stabilizerDeck b p hp i (n+step)
      ∃ (h₀ : c 0 = a 0) (h₁ : c 1 = a 1) (k₀ : k' 0 = l' 0) (k₁ : k' 1 = l' 1),
      compactPeriodCurveIntersection b p hp
        (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c h₀ h₁))
        (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) l' k' k₀ k₁)) =
          (polarBoxOrientationScale : ℚ) := by
  let m := ramificationIndex b i
  have hm₀ : m ≠ 0 := by omega
  obtain ⟨A,hAp,hPolarA⟩ := exists_compactPeriod_straightLift_polarBox b p hp i hr u hu
    huProj huUnbranched a ha₀ σ hσ.ne' hA
  obtain ⟨B,s,hBp,_,_,kL,hkL,hParityL,hLCut⟩ :=
    exists_compactPeriodStraightInterval_radius_cut b p hp i hr u hu huProj l hl₀ η hη.ne hL
  let ρ := min A B / 2
  have hMin : 0 < min A B := lt_min hAp hBp
  have hρ : 0 < ρ := half_pos hMin
  have hρA : ρ < A := (half_lt_self hMin).trans_le (min_le_left _ _)
  have hρB : ρ < B := (half_lt_self hMin).trans_le (min_le_right _ _)
  obtain ⟨tA,P,R,τ,hR,hPoint,hBox,hAxis,hAvoid,hτ,hτMono,hForward,hBackward,
    ⟨q,hq₀,hqRadius,hq,⟨kA,hkA,hParityA,hqRay⟩,hPolar⟩,hSrc,hCent,hOrient⟩ := hPolarA ρ hρ hρA
  obtain ⟨hIn,tL,_,htL,_,hTipL,hShortL⟩ := hLCut ρ hρ hρB
  rw [if_pos hσ] at hParityA
  rw [if_neg (not_lt.mpr hη.le)] at hParityL
  obtain ⟨n,θ,ψ,hN,hθ,hψ,hθπ,hψφ,hSelect⟩ := hSelect kA kL hkA hkL hParityA hParityL
  let d := stabilizerDeck b p hp i
  let c : TopCat.I ⟶ X b p hp := a ≫ d step
  let l' : TopCat.I ⟶ X b p hp := l ≫ d n
  let k' : TopCat.I ⟶ X b p hp := l ≫ d (n+step)
  have hRealProject (x : X b p hp) (z : ℕ) :
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (d z x) =
        schemeComplexPoints.map (compactPeriodProjectionOver b p hp) x :=
    compactPeriodDeckPoint_projection b p hp _ _ x
  have h₀ : c 0 = a 0 := by
    change d step (a 0) = a 0
    exact stabilizerDeck_fixes_branch b p hp i i step (dvd_mul_right _ _) (a 0) (by simpa using hA 0)
  have h₁ : c 1 = a 1 := by
    change d step (a 1) = a 1
    exact stabilizerDeck_fixes_branch b p hp i j step hDivJ (a 1) (by simpa [hJ] using hA 1)
  have hL₀ (z : ℕ) : d z (l 0) = l 0 := stabilizerDeck_fixes_branch b p hp i i z (dvd_mul_right _ _) _
    (by simpa using hL 0)
  have k₀ : k' 0 = l' 0 := (hL₀ (n+step)).trans (hL₀ n).symm
  have k₁ : k' 1 = l' 1 := by
    change stabilizerDeck b p hp i (n+step) (l 1) = d n (l 1)
    rw [stabilizerDeck_add]
    change d step (d n (l 1)) = d n (l 1)
    apply stabilizerDeck_fixes_branch b p hp i k step hDivK
    exact (hRealProject (l 1) n).trans (by simpa [hK] using hL 1)
  refine ⟨n,hN,h₀,h₁,k₀,k₁,?_⟩
  have hC (v : TopCat.I) := (hRealProject (a v) step).trans (hA v)
  have hL' (v : TopCat.I) := (hRealProject (l v) n).trans (hL v)
  have hK' (v : TopCat.I) := (hRealProject (l v) (n+step)).trans (hL v)
  let za := branchRayTip r ρ hIn m kA
  let zc := branchRayTip r ρ hIn m (kA+2*step)
  let zl := branchRayTip r ρ hIn m (kL+2*n)
  let zk := branchRayTip r ρ hIn m (kL+2*(n+step))
  rw [hqRadius] at hqRay
  have hZa : za.val = q := hqRay.symm
  have hz₀ : (0 : ℝ × ℝ) ∈ Icc (-R) R ×ˢ Icc (-R) R :=
    ⟨⟨neg_nonpos.mpr hR.le,hR.le⟩,⟨neg_nonpos.mpr hR.le,hR.le⟩⟩
  obtain ⟨hMem,hVal⟩ := hPolar 0 hz₀
  have hTa : a tA = u za := hPoint.symm.trans (hVal.trans (congrArg u (Subtype.ext (by
    change q*Complex.exp ((0 : ℂ)+(0 : ℂ)*Complex.I) = za.val
    simp [hZa]))))
  have hTc : c tA = u zc := by
    change d step (a tA) = _
    rw [hTa]
    exact compactPeriodPositiveDeckStabilizerPower_rayTip b p hp i hIn u huDeck step kA
  have hTl : l' tL = u zl := by
    change d n (l tL) = _
    rw [hTipL]
    exact compactPeriodPositiveDeckStabilizerPower_rayTip b p hp i hIn u huDeck n kL
  have hTk : k' tL = u zk := by
    change d (n+step) (l tL) = _
    rw [hTipL]
    exact compactPeriodPositiveDeckStabilizerPower_rayTip b p hp i hIn u huDeck (n+step) kL
  have hRange (s : ℕ) (w : TopCat.I) (hw : w.down.val ≤ tL.down.val) : d s (l w) ∈ range u := by
    obtain ⟨z,hz⟩ := hShortL w hw
    let e := stabilizerScalar b i s
    have he : ‖e‖ = 1 := by
      change ‖positivePrimitiveDeckRoot b^(branchExponent b i*s)‖ = 1
      rw [norm_pow,(positivePrimitiveDeckRoot_isPrimitive b).norm'_eq_one b.coverDegree_ne_zero,one_pow]
    exact ⟨finiteBranchDiskRotate e he z,
      (huDeck e (stabilizerScalar_pow_local b i s) he z).symm.trans (congrArg (d s : X b p hp → X b p hp) hz)⟩
  have hNoC (w : TopCat.I) : c w ∉ P '' (Icc (-R) R ×ˢ Icc (-R) R) :=
    hAvoid (stabilizerScalar b i step) _ (stabilizerScalar_step_ne_one b i step hStep (by omega)) w
  let φ := (2*step : ℕ)*Real.pi/m
  obtain ⟨_,_,_,_,hφπ,_⟩ := adjacent_phase_bounds_steps m step hStep hm
  have hψπ : ψ < Real.pi := hψφ.trans_le hφπ.2
  have hφ : φ ∉ Icc θ ψ := fun h => (not_le.mpr hψφ) h.2
  obtain ⟨hZl,hZk⟩ := hSelect ρ
  have hZc : zc.val = q * unitDirection φ := by
    change intervalBranchRay m (kA+2*step) ρ = _
    rw [intervalBranchRay_advance_halfSteps,← hqRay]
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
    exact hEq (a tA) hPoint hOrient
  exact compactPeriodCurveIntersection_adjacent_singleCrossing b p hp i a c l' k'
    h₀ h₁ k₀ k₁ σ η hσ hη hA hC hL' hK' hr u hu huProj q hq₀ hq θ ψ φ
    hθ hψ hθπ hψπ hφπ hφ tA tA tL tL htL htL za zc zl zk
    hZa hZc (by change _ = _; rw [hqRay]; exact hZl) (by change _ = _; rw [hqRay]; exact hZk)
    hTa hTc hTl hTk (hRange n) (hRange (n+step)) P R hR hBox hPoint hSrc hOri
    hAxis hNoC τ hτ hτMono hForward hBackward hPolar

/-- A finite branch of full ramification has one actual point in its
fibre on the compact normalization. -/
theorem compactPeriod_fullRamification_fiber_eq
    (i : IncidenceIndex) (hi : ramificationIndex b i = b.coverDegree)
    (x y : X b p hp)
    (hx : schemeComplexPoints.map (compactPeriodProjectionOver b p hp) x = finiteParameterPoint (p i))
    (hy : schemeComplexPoints.map (compactPeriodProjectionOver b p hp) y = finiteParameterPoint (p i)) :
    x = y := by
  obtain ⟨r,hr,u,_,hProj,_,hUnbranched⟩ :=
    exists_compactPeriod_openBranchDisk_with_unbranched b p hp i
  let z₀ : ball (0 : ℂ) r := ⟨0,mem_ball_self hr⟩
  have hU₀ : schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (u z₀) =
      finiteParameterPoint (p i) := by
    rw [hProj]
    exact congrArg finiteParameterPoint (branchParameter_at_zero b p i)
  let δ := r/2
  have hδ : 0 < δ := half_pos hr
  have hδr : δ < r := half_lt_self hr
  have h (w : X b p hp) (hw : schemeComplexPoints.map (compactPeriodProjectionOver b p hp) w =
      finiteParameterPoint (p i)) : w = u z₀ := by
    have hw' : schemeComplexPoints.map (compactPeriodProjectionOver b p hp) w ∈
        finiteParameterPoint '' ball (p i) (δ ^ ramificationIndex b i) :=
      ⟨p i,mem_ball_self (pow_pos hδ _),hw.symm⟩
    obtain ⟨v,hv,s,_,hs⟩ := finiteBranchDiskTranslateCovers b p hp i hδ hδr u hProj hUnbranched w hw'
    let π := schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
    have he := congrArg π hs
    dsimp only [π] at he
    change schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
        (schemeComplexPoints.map (compactPeriodDeckOver b p hp v hv).hom (u s)) = _ at he
    rw [deckPoint_over b p hp v hv,hProj,hw] at he
    have hs0 : s.val = 0 := by
      have hParam := finiteParameterPoint_injective he
      change p i+s.val^(ramificationIndex b i) = p i at hParam
      exact eq_zero_of_pow_eq_zero (add_left_cancel (hParam.trans (add_zero (p i)).symm))
    have hs' : s = z₀ := Subtype.ext hs0
    have hV : v ^ ramificationIndex b i = 1 := hi.symm ▸ hv
    exact hs.symm.trans ((congrArg (fun z => schemeComplexPoints.map
      (compactPeriodDeckOver b p hp v hv).hom (u z)) hs').trans
      (compactPeriod_branchPoint_fixed b p hp i (u z₀) hU₀ v hV))
  exact (h x hx).trans (h y hy).symm

/-- At a totally ramified endpoint no branch chart or angular
condition needs to be specified for the adjacent pairing. -/
theorem exists_compactPeriod_fullRamification_adjacent_deck_pairing_of_placement
    (i j k : IncidenceIndex) (hi : ramificationIndex b i = b.coverDegree)
    (step : ℕ) (hStep : 0 < step) (hm : 2*step ≤ ramificationIndex b i)
    (hDivJ : branchExponent b j ∣ branchExponent b i*step)
    (hDivK : branchExponent b k ∣ branchExponent b i*step)
    (σ η : ℝ) (hσ : 0 < σ) (hη : η < 0)
    (hJ : p i+(σ : ℂ) = p j) (hK : p i+(η : ℂ) = p k)
    (a l : TopCat.I ⟶ X b p hp)
    (hA : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a t) =
      finiteParameterPoint (p i+(t.down.val : ℂ)*σ))
    (hL : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (l t) =
      finiteParameterPoint (p i+(t.down.val : ℂ)*η))
    (N : ℕ → Prop) (hSelect : AdjacentRayPlacement (ramificationIndex b i) step N) :
    ∃ n : ℕ, N n ∧
      let c := a ≫ stabilizerDeck b p hp i step
      let l' := l ≫ stabilizerDeck b p hp i n
      let k' := l ≫ stabilizerDeck b p hp i (n+step)
      ∃ (h₀ : c 0 = a 0) (h₁ : c 1 = a 1) (k₀ : k' 0 = l' 0) (k₁ : k' 1 = l' 1),
      compactPeriodCurveIntersection b p hp
        (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c h₀ h₁))
        (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) l' k' k₀ k₁)) =
          (polarBoxOrientationScale : ℚ) := by
  have ha₀ : schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a 0) = finiteParameterPoint (p i) :=
    by simpa using hA 0
  have hl₀ : schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (l 0) = finiteParameterPoint (p i) :=
    by simpa using hL 0
  have hAL := compactPeriod_fullRamification_fiber_eq b p hp i hi (a 0) (l 0) ha₀ hl₀
  obtain ⟨r,hr,u,hu,hu₀,hProj,hDeck,hUnbranched⟩ :=
    exists_compactPeriod_openBranchDisk_at_point b p hp i (a 0) ha₀
  exact exists_compactPeriod_adjacent_deck_pairing_of_placement b p hp i j k step hStep hm hDivJ hDivK
    σ η hσ hη hJ hK a l hA hL N hSelect hr u hu hProj hDeck hUnbranched
    hu₀.symm (hAL.symm.trans hu₀.symm)

/-- Any two Gaussian lifts over consecutive real intervals admit
actual deck differences with nonzero native intersection. -/
theorem exists_compactGaussian_adjacent_deck_pairing
    (i j k : IncidenceIndex) (σ η : ℝ) (hσ : 0 < σ) (hη : η < 0)
    (hJ : p i+(σ : ℂ) = p j) (hK : p i+(η : ℂ) = p k)
    (a l : TopCat.I ⟶ X CoverType.gaussian p hp)
    (hA : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver .gaussian p hp) (a t) =
      finiteParameterPoint (p i+(t.down.val : ℂ)*σ))
    (hL : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver .gaussian p hp) (l t) =
      finiteParameterPoint (p i+(t.down.val : ℂ)*η)) :
    ∃ n : ℕ,
      let c := a ≫ stabilizerDeck .gaussian p hp i 2
      let l' := l ≫ stabilizerDeck .gaussian p hp i n
      let k' := l ≫ stabilizerDeck .gaussian p hp i (n+2)
      ∃ (h₀ : c 0 = a 0) (h₁ : c 1 = a 1) (k₀ : k' 0 = l' 0) (k₁ : k' 1 = l' 1),
      compactPeriodCurveIntersection .gaussian p hp
        (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c h₀ h₁))
        (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) l' k' k₀ k₁)) ≠ 0 := by
  have hExp (j : IncidenceIndex) : branchExponent .gaussian j = 1 := by cases j <;> rfl
  have hRam : ramificationIndex .gaussian i = 4 := by simp [ramificationIndex,hExp,CoverType.coverDegree]
  have hm : 2*2 ≤ ramificationIndex .gaussian i := by omega
  obtain ⟨n,_,h₀,h₁,k₀,k₁,hEq⟩ := exists_compactPeriod_fullRamification_adjacent_deck_pairing_of_placement
    .gaussian p hp i j k hRam 2 (by decide) hm (by simp [hExp]) (by simp [hExp]) σ η hσ hη hJ hK a l hA hL
    (fun _ => True) (usualAdjacentRayPlacement _ 2 (by decide) hm)
  exact ⟨n,h₀,h₁,k₀,k₁,fun hz => (Int.cast_ne_zero.mpr polarBoxOrientationScale_ne_zero) (hEq.symm.trans hz)⟩

/-- The square of the adjacent Gaussian pairing is independent of
the two choices of initial sheets. -/
theorem compactGaussian_adjacent_halfTurn_pairing_sq
    (i j k : IncidenceIndex) (σ η : ℝ) (hσ : 0 < σ) (hη : η < 0)
    (hJ : p i+(σ : ℂ) = p j) (hK : p i+(η : ℂ) = p k)
    (a l : TopCat.I ⟶ X CoverType.gaussian p hp)
    (hA : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver .gaussian p hp) (a t) =
      finiteParameterPoint (p i+(t.down.val : ℂ)*σ))
    (hL : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver .gaussian p hp) (l t) =
      finiteParameterPoint (p i+(t.down.val : ℂ)*η))
    (ha₀ : stabilizerDeck .gaussian p hp i 2 (a 0) = a 0)
    (ha₁ : stabilizerDeck .gaussian p hp i 2 (a 1) = a 1)
    (hl₀ : stabilizerDeck .gaussian p hp i 2 (l 0) = l 0)
    (hl₁ : stabilizerDeck .gaussian p hp i 2 (l 1) = l 1) :
    compactPeriodCurveIntersection .gaussian p hp
      (ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) a
        (stabilizerDeck .gaussian p hp i 2) ha₀ ha₁))
      (ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) l
        (stabilizerDeck .gaussian p hp i 2) hl₀ hl₁)) ^ 2 =
          (polarBoxOrientationScale : ℚ)^2 := by
  have hExp (j : IncidenceIndex) : branchExponent .gaussian j = 1 := by cases j <;> rfl
  have hRam : ramificationIndex .gaussian i = 4 := by simp [ramificationIndex,hExp,CoverType.coverDegree]
  have hm : 2*2 ≤ ramificationIndex .gaussian i := by omega
  have hPlace : AdjacentRayPlacement (ramificationIndex .gaussian i) 2 (fun n => n=0 ∨ n=2) := by
    rw [hRam]
    intro a' l' _ _ ha hl
    obtain ⟨n,θ,ψ,hn,hθ,hψ,hθπ,hψπ,h⟩ := gaussian_adjacent_ray_placement a' l' ha hl
    exact ⟨n,θ,ψ,hn,hθ,hψ,hθπ,by norm_num at *; linarith,h⟩
  obtain ⟨n,hn,k₀,k₁,m₀,m₁,hEq⟩ :=
    exists_compactPeriod_fullRamification_adjacent_deck_pairing_of_placement
      .gaussian p hp i j k hRam 2 (by decide) hm (by simp [hExp]) (by simp [hExp])
      σ η hσ hη hJ hK a l hA hL (fun n => n=0 ∨ n=2) hPlace
  let Z := ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) l
    (stabilizerDeck .gaussian p hp i 2) hl₀ hl₁)
  let B := compactPeriodCurveIntersectionForm .gaussian p hp
  let A := ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) a
    (stabilizerDeck .gaussian p hp i 2) ha₀ ha₁)
  change (B A Z)^2 = _
  change B A (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ)
    (l ≫ stabilizerDeck .gaussian p hp i n) (l ≫ stabilizerDeck .gaussian p hp i (n+2))
    m₀ m₁)) = _ at hEq
  rcases hn with rfl | rfl
  · have hZ : ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ)
        (l ≫ stabilizerDeck .gaussian p hp i 0) (l ≫ stabilizerDeck .gaussian p hp i 2)
        m₀ m₁) = Z := by
      apply congrArg (ChainRepresentatives.chainClass _ 1)
      apply Subtype.ext
      change _ - periodEdge (R := ℚ) (l ≫ stabilizerDeck .gaussian p hp i 0) =
        _ - periodEdge (R := ℚ) l
      rw [stabilizerDeck_zero,Category.comp_id]
    rw [hZ] at hEq
    rw [hEq]
  · have hZ : ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ)
        (l ≫ stabilizerDeck .gaussian p hp i 2) (l ≫ stabilizerDeck .gaussian p hp i 4)
        m₀ m₁) = -Z := by
      rw [← map_neg]
      apply congrArg (ChainRepresentatives.chainClass _ 1)
      apply Subtype.ext
      change periodEdge (R := ℚ) (l ≫ stabilizerDeck .gaussian p hp i 4) -
        periodEdge (R := ℚ) (l ≫ stabilizerDeck .gaussian p hp i 2) =
          -(periodEdge (R := ℚ) (l ≫ stabilizerDeck .gaussian p hp i 2) - periodEdge (R := ℚ) l)
      rw [gaussianStabilizerDeck_four,Category.comp_id,neg_sub]
    rw [hZ,map_neg] at hEq
    rw [← hEq,neg_sq]

#print axioms exists_compactPeriod_adjacent_deck_pairing_of_placement
#print axioms exists_compactPeriod_fullRamification_adjacent_deck_pairing_of_placement
#print axioms exists_compactGaussian_adjacent_deck_pairing
#print axioms compactGaussian_adjacent_halfTurn_pairing_sq

end

end MumfordUpstream.CyclicPeriodCompactCurve
