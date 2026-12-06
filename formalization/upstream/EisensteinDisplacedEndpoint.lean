import MumfordUpstream.CyclicPeriodEndpointArcPairing
import MumfordUpstream.CyclicEisensteinAdjacentPairing
import MumfordUpstream.CyclicPeriodStraightLiftPolarBox
import MumfordUpstream.PeriodDisplacedRayCut

/-! At the second deck translate the displaced arc misses the
initial end and crosses once at the oppositely oriented terminal end. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Metric Set Topology Mumford.Cubic Mumford.CyclicPeriodField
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
set_option maxHeartbeats 2800000

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev b := CoverType.eisenstein
private abbrev X := schemePointSpace (compactPeriodOver b p hp)
private abbrev V := compactPeriodVariety b p hp
private abbrev M := (V p hp).analyticSpace
private abbrev dim := (V p hp).complexDimension
private abbrev D := compactPeriodPositiveDeck b p hp

local instance eisensteinDisplacedPointsT2 : T2Space (schemeComplexPoints (compactPeriodOver b p hp)) :=
  compactPeriodPoints_t2Space b p hp

private theorem angle_multiplier (i : IncidenceIndex) (step : ℕ) (h : branchExponent b i*step = 2) :
    ramificationIndex b i = 3*step := by
  cases i <;> simp [b,branchExponent,ramificationIndex,CoverType.firstExponent,CoverType.coverDegree] at h ⊢
  all_goals omega

private theorem angle_of_step (m step : ℕ) (h : m = 3*step) (hs : 0 < step) :
    ((2*step : ℕ) : ℝ)*Real.pi/m = 2*Real.pi/3 := by
  have hS : (step : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  rw [h]
  push_cast
  field_simp

private theorem unitDirection_add' (θ ψ : ℝ) :
    unitDirection (θ+ψ) = unitDirection θ*unitDirection ψ := by
  simp [unitDirection,Complex.ofReal_add,add_mul,Complex.exp_add]

private theorem companion_ray (m step k : ℕ) (hm : m = 3*step) (hs : 0 < step) (ρ : ℝ) :
    intervalBranchRay m (k+2*(2*step)) ρ = intervalBranchRay m k ρ*unitDirection (-(2*Real.pi/3)) := by
  have he : intervalBranchRay m (k+2*(2*step)) ρ*unitDirection (2*Real.pi/3) = intervalBranchRay m k ρ := by
    rw [← angle_of_step m step hm hs,← intervalBranchRay_advance_halfSteps,
      show (k+2*(2*step))+2*step = k+2*m by omega,intervalBranchRay_add_turn (by omega)]
  have hInv : unitDirection (2*Real.pi/3)*unitDirection (-(2*Real.pi/3)) = 1 := by
    rw [← unitDirection_add',add_neg_cancel]
    simp [unitDirection]
  have he' := congrArg (·*unitDirection (-(2*Real.pi/3))) he
  rwa [mul_assoc,hInv,mul_one] at he'

/-- A given actual displaced square supplies its own branch arc.
The sign of the real outgoing slope decides whether that arc
crosses the original two rays. -/
theorem exists_eisenstein_secondTranslateEnd
    (i : IncidenceIndex) (a : TopCat.I ⟶ X p hp) (σ ε : ℝ) (hσ : σ ≠ 0) (hε : 0 < ε)
    (ha : ∀ w : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a w) =
      finiteParameterPoint (p i+(w.down.val : ℂ)*σ))
    (F : C(closedIntervalSquare,X p hp)) (hBottom : periodSquareSlice F 0 = a)
    (hSide : ∀ v : unitInterval, periodSquareSlice F v 0 = a 0)
    (hLinear : ∀ s : closedIntervalSquare, s.val.1 ≤ 1/2 →
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (F s) =
        finiteParameterPoint (p i+(s.val.1 : ℂ)*(σ+((ε*s.val.2 : ℝ) : ℂ)*Complex.I))) :
    ∃ (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1/2),
      ∀ v : Ioc (0 : ℝ) δ,
        let v' : unitInterval := ⟨v.val,⟨v.property.1.le,v.property.2.trans (by linarith)⟩⟩
        let l := periodSquareSlice F v' ≫ D p hp 2
        let k := periodSquareSlice F v' ≫ D p hp 4
        let c := a ≫ D p hp 2
        ∃ A : NativePeriodEndArc l k,
          ∃ G : ∀ h : σ < 0, IntervalEndCrossing (M := M p hp) (dim p hp)
            (compactPeriod_complexDimension b p hp) c a A.arc,
          ∀ w : TopCat.I, A.arc w ∈ range a ∪ range c → ∃ h : σ < 0, A.arc w = (G h).P 0 := by
  let π := schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
  let m := ramificationIndex b i
  have hm : m ≠ 0 := by have := ramificationIndex_ge_two b i; omega
  let c := a ≫ D p hp 2
  let F₂ : C(closedIntervalSquare,X p hp) := (D p hp 2).hom.comp F
  have hc (w : TopCat.I) : π (c w) = finiteParameterPoint (p i+(w.down.val : ℂ)*σ) :=
    (compactPeriodDeckPoint_projection b p hp _ _ (a w)).trans (ha w)
  have hc₀ : π (c 0) = finiteParameterPoint (p i) := by simpa using hc 0
  have hBot₂ : periodSquareSlice F₂ 0 = c := by
    exact congrArg (· ≫ D p hp 2) hBottom
  have hSide₂ (v : unitInterval) : periodSquareSlice F₂ v 0 = c 0 :=
    congrArg (D p hp 2 : X p hp → X p hp) (hSide v)
  have hLin₂ (s : closedIntervalSquare) (hs : s.val.1 ≤ 1/2) :
      π (F₂ s) = finiteParameterPoint (p i+(s.val.1 : ℂ)*(σ+((ε*s.val.2 : ℝ) : ℂ)*Complex.I)) :=
    (compactPeriodDeckPoint_projection b p hp _ _ (F s)).trans (hLinear s hs)
  obtain ⟨r,hr,u,hu,hu₀,hProj,hDeck,hUB⟩ :=
    exists_compactPeriod_openBranchDisk_at_point b p hp i (c 0) hc₀
  obtain ⟨Amax,hAmax,hPolarA⟩ :=
    exists_compactPeriod_straightLift_polarBox b p hp i hr u hu hProj hUB c hu₀.symm σ hσ hc
  have hSide' (v : unitInterval) :
      F₂ ⟨(0,v.val),⟨by simp,v.property⟩⟩ = u ⟨0,mem_ball_self hr⟩ :=
    (hSide₂ v).trans hu₀.symm
  obtain ⟨δ,hδ,hδ',hRayPair⟩ := exists_compactPeriod_displaced_endpoint_ray_pair b p hp
    i F₂ σ ε hσ hε hLin₂ hr u hu hProj hSide'
  refine ⟨δ,hδ,hδ',?_⟩
  intro v
  dsimp only
  let v' : unitInterval := ⟨v.val,⟨v.property.1.le,v.property.2.trans (by linarith)⟩⟩
  let l := periodSquareSlice F₂ v'
  let k := periodSquareSlice F v' ≫ D p hp 4
  obtain ⟨d₀,d₁,hd₀,hd₁,hd₀',hd₁',q₀,q₁,hq₀,hq₁,hAng,hRay₀,hRay₁⟩ := hRayPair v
  have hq₀' : q₀ ≠ 0 := by
    intro h
    rw [h,zero_pow hm] at hq₀
    exact (div_ne_zero (Complex.ofReal_ne_zero.mpr hσ) (by norm_num)) hq₀.symm
  have hq₁' : q₁ ≠ 0 := by
    intro h
    rw [h,zero_pow hm] at hq₁
    have he := congrArg Complex.re ((eq_div_iff (by norm_num : (2:ℂ) ≠ 0)).mp hq₁)
    simp [Complex.mul_re] at he
    exact hσ he.symm
  let R₀ := min Amax (min (d₀^((m : ℝ)⁻¹)*‖q₀‖) (d₁^((m : ℝ)⁻¹)*‖q₁‖))
  let ρ := R₀/2
  have hMin : 0 < R₀ := lt_min hAmax (lt_min
    (mul_pos (Real.rpow_pos_of_pos hd₀ _) (norm_pos_iff.mpr hq₀'))
    (mul_pos (Real.rpow_pos_of_pos hd₁ _) (norm_pos_iff.mpr hq₁')))
  have hρ : 0 < ρ := half_pos hMin
  have hA : ρ < Amax := (half_lt_self hMin).trans_le (min_le_left _ _)
  have hA₀ : ρ < d₀^((m : ℝ)⁻¹)*‖q₀‖ := (half_lt_self hMin).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hA₁ : ρ < d₁^((m : ℝ)⁻¹)*‖q₁‖ := (half_lt_self hMin).trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨t₀,w₀,_,_,hw₀,hNorm₀,hw₀',_⟩ := periodSquareSlice_cut_of_ray b p hp F₂ 0
    m hm hr u (hSide' 0) d₀ hd₀ hd₀' q₀ hq₀' hRay₀ ρ hρ hA₀
  obtain ⟨t,w₁,ht,ht',hw₁,_,hw₁',hShort⟩ := periodSquareSlice_cut_of_ray b p hp F₂ v'
    m hm hr u (hSide' v') d₁ hd₁ hd₁' q₁ hq₁' hRay₁ ρ hρ hA₁
  obtain ⟨tA,P,R,τ,hR,hPoint,hBox,hAxis,hAvoid,hτ,hτMono,hForward,hBackward,
    ⟨q,hq₀'',hqR,hq,⟨ka,_,_,hqRay⟩,hPolar⟩,hSrc,_,hOrient⟩ := hPolarA ρ hρ hA
  have hz : (0 : ℝ × ℝ) ∈ Icc (-R) R ×ˢ Icc (-R) R :=
    ⟨⟨neg_nonpos.mpr hR.le,hR.le⟩,⟨neg_nonpos.mpr hR.le,hR.le⟩⟩
  let z₀ : ball (0 : ℂ) r := ⟨q,mem_ball_zero_iff.mpr hq⟩
  obtain ⟨_,hAt⟩ := hPolar 0 hz
  have hCa : c tA = u z₀ := by
    refine hPoint.symm.trans (hAt.trans (congrArg u (Subtype.ext ?_)))
    change q*Complex.exp ((0:ℂ)+(0:ℂ)*Complex.I) = q
    simp
  have hCa' : c t₀ = u w₀ := (congrArg (fun f : TopCat.I ⟶ X p hp => f t₀) hBot₂).symm.trans hw₀'
  have hTeq := compactPeriod_straightLift_circle_uniqueTime b p hp i u hProj c σ hσ hc
    tA t₀ z₀ w₀ hCa hCa' (hqR.trans hNorm₀.symm)
  have hQ : q = (ρ : ℂ)*(q₀/(‖q₀‖ : ℂ)) :=
    (congrArg Subtype.val (hu.injective (hCa.symm.trans ((congrArg c hTeq).trans hCa')))).trans hw₀
  let w := 1+((ε*v.val/σ : ℝ) : ℂ)*Complex.I
  let θ := w.arg/(m : ℝ)
  let ψ := θ+2*Real.pi/3
  let φ := -(2*Real.pi/3)
  have hRere : 0 < w.re := by simp [w,Complex.mul_re]
  have hTheta := principal_branch_root_abs_angle_lt m hm w hRere
  obtain ⟨step,hStep,_,hSq⟩ := eisenstein_branch_square_step i
  have hM := angle_multiplier i step hSq
  have hθBounds : -(Real.pi/3) < θ ∧ θ < Real.pi/3 := by
    have hmR : (3:ℝ) ≤ m := by
      exact_mod_cast (show 3 ≤ m by omega)
    exact abs_lt.mp (hTheta.trans_le (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hmR))
  have hθπ : -Real.pi < θ := by linarith only [hθBounds.1,Real.pi_pos]
  have hψπ : ψ < Real.pi := by dsimp [ψ]; linarith only [hθBounds.2]
  have hψ : 0 < ψ := by dsimp [ψ]; linarith only [hθBounds.1,Real.pi_pos]
  have hθψ : θ ≤ ψ := by dsimp [ψ]; linarith only [Real.pi_pos]
  have hφπ : -Real.pi < φ ∧ φ ≤ Real.pi := by dsimp [φ]; constructor <;> linarith [Real.pi_pos]
  have hφ : φ ∉ Icc θ ψ := by
    intro h
    have h₁ := h.1
    dsimp [φ] at h₁
    linarith only [h₁,hθBounds.1,Real.pi_pos]
  have hLeft : w₁.val = q*unitDirection θ := by
    change w₁.val = q*unitDirection ((1+((ε*v.val/σ : ℝ):ℂ)*Complex.I).arg/(m:ℝ))
    rw [hw₁,hAng,← mul_assoc,← hQ]
  let e := stabilizerDeck b p hp i
  have hE (n : ℕ) : e n = D p hp (branchExponent b i*n) :=
    (compactPeriodPositiveDeck_of_local b p hp i n).symm
  have hE₂ : e step = D p hp 2 := (hE step).trans (congrArg (D p hp) hSq)
  have hE₄ : e (2*step) = D p hp 4 := (hE _).trans (congrArg (D p hp) (by
    calc
      branchExponent b i*(2*step) = 2*(branchExponent b i*step) := by ring
      _ = 4 := by rw [hSq]))
  have hD (n k : ℕ) := compactPeriodPositiveDeck_add b p hp n k
  have hClose : l ≫ e step = k := by
    change (periodSquareSlice F v' ≫ D p hp 2) ≫ e step = periodSquareSlice F v' ≫ D p hp 4
    rw [Category.assoc,hE₂,← hD 2 2]
  have hD₀ : D p hp 0 = 𝟙 (X p hp) := by
    have h := compactPeriodPositiveDeck_of_local b p hp i 0
    rw [mul_zero,stabilizerDeck_zero] at h
    exact h
  have hD₆ : D p hp 6 = 𝟙 (X p hp) := (compactPeriodPositiveDeck_mod b p hp 6).trans hD₀
  have hCclose : c ≫ e (2*step) = a := by
    change (a ≫ D p hp 2) ≫ e (2*step) = a
    rw [Category.assoc,hE₄,← hD 2 4]
    change a ≫ D p hp 6 = a
    rw [hD₆,Category.comp_id]
  let rot := stabilizerScalar b i step
  have hRot : rot = unitDirection (2*Real.pi/3) := by
    change positivePrimitiveDeckRoot b^(branchExponent b i*step) = _
    rw [positiveDeckStabilizerPower_eq_ray]
    change ((1:ℝ):ℂ)*unitDirection (((2*step : ℕ):ℝ)*Real.pi/m) = _
    rw [Complex.ofReal_one,one_mul,angle_of_step m step hM hStep]
  have hRotNorm : ‖rot‖ = 1 := by
    rw [hRot]
    change ‖Complex.exp (((2*Real.pi/3 : ℝ) : ℂ)*Complex.I)‖ = 1
    exact Complex.norm_exp_ofReal_mul_I _
  have hRotPow : rot^ramificationIndex b i = 1 := stabilizerScalar_pow_local b i step
  let w₂ := finiteBranchDiskRotate rot hRotNorm w₁
  have hRight : w₂.val = q*unitDirection ψ := by
    change rot*w₁.val = _
    rw [hRot,hLeft,unitDirection_add']
    ring
  have hLtip : l t = u w₁ := hw₁'
  have hKtip : k t = u w₂ := by
    have h := hDeck rot hRotPow hRotNorm w₁
    rw [← hClose]
    change e step (l t) = _
    exact (congrArg (e step : X p hp → X p hp) hLtip).trans h
  have hShort' (v : TopCat.I) (hv : v.down.val ≤ t.down.val) : k v ∈ range u := by
    obtain ⟨q,hq⟩ := hShort v hv
    refine ⟨finiteBranchDiskRotate rot hRotNorm q,?_⟩
    rw [← hClose]
    exact (hDeck rot hRotPow hRotNorm q).symm.trans (congrArg (e step : X p hp → X p hp) hq)
  have hl₀ : π (l 0) = finiteParameterPoint (p i) := by
    rw [show l 0 = c 0 from hSide₂ v']
    exact hc₀
  have hk₀ : k 0 = l 0 := by
    rw [← hClose]
    exact (compactPeriodPositiveDeckPower_fixes_branch_iff b p hp i (l 0) hl₀
      (branchExponent b i*step)).mpr (dvd_mul_right _ _)
  obtain ⟨A,_,hArc⟩ := exists_nativePeriodEndArc_of_circle hr (X := X p hp) u hu l k hk₀ t ht ht'
    hShort hShort' q hq θ ψ w₁ w₂ hLtip hKtip hLeft hRight
  rw [hqR] at hqRay
  have hρr : |ρ| < r := by rw [abs_of_pos hρ,← hqR]; exact hq
  let za := branchRayTip r ρ hρr m (ka+2*(2*step))
  have hzA : z₀ = branchRayTip r ρ hρr m ka := Subtype.ext hqRay
  have haTip : a tA = u za := by
    rw [← hCclose]
    change e (2*step) (c tA) = _
    rw [hCa,hzA]
    exact compactPeriodPositiveDeckStabilizerPower_rayTip b p hp i hρr u hDeck (2*step) ka
  have haPhase : za.val = q*unitDirection φ := by
    change intervalBranchRay m (ka+2*(2*step)) ρ = _
    rw [hqRay]
    exact companion_ray m step ka hM hStep ρ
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
    exact hEq (c tA) hPoint hOrient
  have hNo (s : TopCat.I) : a s ∉ P '' (Icc (-R) R ×ˢ Icc (-R) R) := by
    rw [← hCclose]
    exact hAvoid (stabilizerScalar b i (2*step)) _
      (stabilizerScalar_step_ne_one b i _ (by omega) (by omega)) s
  have hIm : w.im = ε*v.val/σ := by simp [w,Complex.mul_im]
  have hNeg (h : σ < 0) : θ < 0 := by
    apply principal_branch_root_angle_neg _ hm
    rw [hIm]
    exact div_neg_of_pos_of_neg (mul_pos hε v.property.1) h
  let G (h : σ < 0) : IntervalEndCrossing (M := M p hp) (dim p hp) (compactPeriod_complexDimension b p hp) c a A.arc :=
    ⟨P,R,hR,hBox,hSrc,hOri,hAxis,hNo,τ,hτ,hτMono,hForward,hBackward,r,u,hu.injective,
      q,hq₀'',hq,hPolar,θ,ψ,hNeg h,hψ,hθπ,hψπ,hArc⟩
  refine ⟨A,G,?_⟩
  intro t' hT
  have hT' : branchDiskCircleArc (X := X p hp) u q hq θ ψ t' ∈ range a ∪ range c := by
    have he := congrArg (fun f : TopCat.I ⟶ X p hp => f t') hArc
    exact he ▸ hT
  by_cases hSig : σ < 0
  · refine ⟨hSig,?_⟩
    have hVal := compactPeriod_adjacentCircle_contacts b p hp i u hu.injective hProj c a σ hσ hc ha
      tA tA z₀ za hCa haTip q hq₀'' hq rfl θ ψ φ hθψ hθπ hψπ hφπ hφ haPhase t'
      (by rw [union_comm]; exact hT')
    exact (congrArg (fun f : TopCat.I ⟶ X p hp => f t') hArc).trans (hVal.trans hPoint.symm)
  · have hθ₀ : 0 < θ := by
      apply principal_branch_root_angle_pos _ hm
      rw [hIm]
      exact div_pos (mul_pos hε v.property.1) (lt_of_le_of_ne (le_of_not_gt hSig) hσ.symm)
    have hθExcl : (0:ℝ) ∉ Icc θ ψ := fun h => hθ₀.not_ge h.1
    have hDisA := compactPeriod_arc_avoids_one_straight_lift b p hp i u hu.injective hProj a σ hσ ha
      tA za haTip q hq₀'' hq θ ψ φ hθψ hθπ hψπ hφπ hφ haPhase
    have hDisC := compactPeriod_arc_avoids_one_straight_lift b p hp i u hu.injective hProj c σ hσ hc
      tA z₀ hCa q hq₀'' hq θ ψ 0 hθψ hθπ hψπ
        ⟨neg_lt_zero.mpr Real.pi_pos,Real.pi_pos.le⟩ hθExcl (by simp [z₀,unitDirection])
    exact False.elim (Set.disjoint_left.mp (disjoint_union_left.mpr ⟨hDisA,hDisC⟩) hT' (mem_range_self t'))

#print axioms exists_eisenstein_secondTranslateEnd

end

end MumfordUpstream.CyclicPeriodCompactCurve
