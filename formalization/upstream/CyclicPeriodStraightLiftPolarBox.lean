import MumfordUpstream.PolarBoxLocalOrientation
import MumfordUpstream.CyclicPeriodLiftedBranchRay
import MumfordUpstream.CurveCrossingCarrier

/-! An actual lifted straight branch interval admits a polar square
through one interior point. Its preimage is horizontal in that square,
which can be chosen isolated from all other deck translates. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Set Metric Filter TopologicalSpace Topology Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.CycleClass.Geometric.ComplexChartOrientation.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.ComplexLocalTopHomology.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalChartMaps.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicTopology.LocalHomology
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped Manifold Topology

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

local notation "V₀" => (compactPeriodOver b p hp)
local notation "M" => (schemeComplexPoints V₀)
local notation "E" => (RegularSmoothness.NativeModel V₀)

local instance : IsIntegral (V₀).left := compactPeriodCurve_isIntegral b p hp
local instance : Smooth (V₀).hom := by
  cases b
  · exact compactGaussianStructureMap_smooth p hp
  · exact compactEisensteinStructureMap_smooth p hp
local instance : T2Space M := compactPeriodPoints_t2Space b p hp

private abbrev nativeDimension :=
  OAI.AlgebraicGeometry.Betti.AffineDimension.Realization.functionFieldDifferentialDimension (V₀).hom

local notation "n" => (nativeDimension b p hp)

private theorem nativeDimension_eq_one : n = 1 :=
  compactPeriod_functionFieldDifferentialDimension b p hp

private abbrev square (R : ℝ) := Icc (-R) R ×ˢ Icc (-R) R

private theorem exists_square_subset {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (h₀ : (0 : ℝ × ℝ) ∈ O) :
    ∃ R : ℝ, 0 < R ∧ square R ⊆ O := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds h₀)
  refine ⟨r/2,half_pos hr,fun z hz => hs (mem_ball.mpr ?_)⟩
  rw [Prod.dist_eq]
  apply max_lt
  · change dist z.1 0 < r
    rw [dist_zero_right,Real.norm_eq_abs]
    exact (abs_le.mpr hz.1).trans_lt (half_lt_self hr)
  · change dist z.2 0 < r
    rw [dist_zero_right,Real.norm_eq_abs]
    exact (abs_le.mpr hz.2).trans_lt (half_lt_self hr)

/-- Every sufficiently small circle in the chosen branch disk gives
an isolated polar square about the selected actual lift. The square
is in the original compact curve. -/
theorem exists_compactPeriod_straightLift_polarBox
    (i : IncidenceIndex) {r : ℝ} (hr : 0 < r) (u : C(ball (0 : ℂ) r, M))
    (hOpen : IsOpenEmbedding u)
    (hProj : ∀ s : ball (0 : ℂ) r,
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (u s) =
        finiteParameterPoint (branchParameter b p i s.val))
    (hUnbranched : ∀ s : ball (0 : ℂ) r, s.val ≠ 0 → ∃ x : unbranchedCover b p,
      u s = compactPeriodPathInclusion b p hp x)
    (a : TopCat.I ⟶ schemePointSpace (compactPeriodOver b p hp))
    (ha₀ : a 0 = u ⟨0,mem_ball_self hr⟩)
    (σ : ℝ) (hσ : σ ≠ 0)
    (ha : ∀ t : TopCat.I,
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a t) =
        finiteParameterPoint (p i + (t.down.val : ℂ) * σ)) :
    ∃ ρMax : ℝ, 0 < ρMax ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρMax →
    ∃ (t : TopCat.I) (P : OpenPartialHomeomorph (ℝ × ℝ) M) (R : ℝ) (f : ℝ → ℝ),
      0 < R ∧ P 0 = a t ∧ square R ⊆ P.source ∧
      (∀ z ∈ square R, P z ∈ Set.range a → z.2 = 0) ∧
      (∀ (v : ℂ) (hv : v ^ b.coverDegree = 1), v ≠ 1 →
        ∀ s : TopCat.I, schemeComplexPoints.map
          (compactPeriodDeckOver b p hp v hv).hom (a s) ∉ P '' square R) ∧
      Continuous f ∧ StrictMono f ∧
      (∀ v ∈ Icc (-R) R, ∃ hv : f v ∈ Icc (0 : ℝ) 1, P (v,0) = a (ULift.up ⟨f v,hv⟩)) ∧
      (∀ z ∈ square R, ∀ w : TopCat.I, P z = a w → w.down.val = f z.1) ∧
      (∃ c : ℂ, c ≠ 0 ∧ ‖c‖ = ρ ∧ ‖c‖ < r ∧
        (∃ k : ℕ, k < 2 * ramificationIndex b i ∧
          (-1 : ℂ)^k = (if 0 < σ then 1 else -1) ∧
          c = intervalBranchRay (ramificationIndex b i) k ‖c‖) ∧
        ∀ z ∈ square R,
        ∃ hz : c * Complex.exp ((z.1 : ℂ) + (z.2 : ℂ)*Complex.I) ∈ ball (0 : ℂ) r,
          P z = u ⟨c * Complex.exp ((z.1 : ℂ) + (z.2 : ℂ)*Complex.I),hz⟩) ∧
      let P' := planeCoordinates.toOpenPartialHomeomorph.trans P
      ∃ (hP'₀ : 0 ∈ P'.source) (hP' : P' 0 = a t),
        (openPartialLocalHomologyIsoTo (X := TopCat.of TransverseSquareOrientation.RealPlane)
          (Y := TopCat.of M) P' 0 (a t) hP'₀ hP' 2).hom
          (FundamentalClass.Singular.standardLocalClass ℤ 2) =
          polarBoxOrientationScale • cast
            (congrArg (fun k => ↥(localSingularHomology (TopCat.of M) (a t) k))
              (congrArg (2 * ·) (nativeDimension_eq_one b p hp)))
            (complexCanonicalLocalClass (p := n) (show M from a t)) := by
  let m := ramificationIndex b i
  have hm : m ≠ 0 := by have := ramificationIndex_ge_two b i; omega
  obtain ⟨δ,hδ,hδ₁,A,hA,k,hk,hParity,hRay⟩ :=
    compactPeriodStraightInterval_ordered_branch_ray b p hp i hr u hOpen hProj a ha₀ σ hσ ha
  let ρMax := δ^((m : ℝ)⁻¹) * A
  refine ⟨ρMax,mul_pos (Real.rpow_pos_of_pos hδ _) hA,?_⟩
  intro ρ hρ hρMax
  let T := (ρ/A)^m
  have hρA : 0 < ρ/A := div_pos hρ hA
  have hPow : (δ^((m : ℝ)⁻¹))^m = δ := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hδ.le,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm),Real.rpow_one]
  have hT : T ∈ Ioo (0 : ℝ) δ :=
    ⟨pow_pos hρA _,(pow_lt_pow_left₀ ((div_lt_iff₀ hA).mpr hρMax) hρA.le hm).trans_eq hPow⟩
  let t : TopCat.I := ULift.up ⟨T,⟨hT.1.le,hT.2.le.trans hδ₁⟩⟩
  have ht : t.down.val ∈ Ioo (0 : ℝ) δ := hT
  obtain ⟨s,hs,hsa⟩ := hRay t.down.val ht
  have hsa' : a t = u s := hsa
  have hRad₀ : t.down.val ^ ((m : ℝ)⁻¹) * A = ρ := by
    change (((ρ/A)^m)^((m : ℝ)⁻¹)) * A = _
    rw [Real.pow_rpow_inv_natCast hρA.le hm,div_mul_cancel₀ _ hA.ne']
  rw [hRad₀] at hs
  let time (v : ℝ) := (ρ * Real.exp v / A)^m
  have hTimePos (v : ℝ) : 0 < ρ * Real.exp v / A := div_pos (mul_pos hρ (Real.exp_pos _)) hA
  have hTimeC : Continuous time := ((continuous_const.mul Real.continuous_exp).div_const A).pow m
  have hTimeStrict : StrictMono time := by
    intro v w hvw
    exact pow_lt_pow_left₀ (div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hvw) hρ) hA) (hTimePos v).le hm
  have hTime₀ : time 0 = t.down.val := by
    change (ρ * Real.exp 0 / A)^m = (ρ/A)^m
    simp
  have hs₀ : s.val ≠ 0 := by
    intro hz
    have he := norm_intervalBranchRay m k ρ
    rw [← hs,hz,norm_zero,abs_of_pos hρ] at he
    exact hρ.ne' he.symm
  obtain ⟨x,hx⟩ := hUnbranched s hs₀
  let θ := intervalBranchRayAngle m k
  let H := rayCircleCrossingChart ρ θ hρ
  have hH : H 0 = s.val := by
    rw [hs,rayCircleCrossingChart_apply,Complex.exp_zero,mul_one]
    rfl
  obtain ⟨e,P,hP₀,hP,hFormula,hOrientation⟩ :=
    compactPeriodBranchDisk_rayCircleOrientation b p hp i u hOpen hProj hUnbranched s ρ θ hρ hH
  let V : Set TopCat.I := {w : TopCat.I | w.down.val ∈ Ioo (0 : ℝ) δ}
  have hV : IsOpen V := isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_uliftDown)
  obtain ⟨W,hW₀,hWT,hWDeck⟩ := exists_open_isolating_straightLift b p hp a (p i) (σ : ℂ)
    (Complex.ofReal_ne_zero.mpr hσ) ha t x (hsa'.trans hx) V hV ht
  let E₀ := Complex.equivRealProdCLM.symm
  let F := (E₀.toHomeomorph.trans e.symm.toHomeomorph).toOpenPartialHomeomorph.trans P
  have hF (z : ℝ × ℝ) (hz : H (E₀ z) ∈ ball (0 : ℂ) r) :
      F z = u ⟨H (E₀ z),hz⟩ := by
    change P (e.symm (E₀ z)) = _
    have hEq := hFormula (e.symm (E₀ z)) (by
      rw [e.apply_symm_apply]
      exact hz)
    refine hEq.trans (congrArg u (Subtype.ext ?_))
    change H (e (e.symm (E₀ z))) = H (E₀ z)
    rw [e.apply_symm_apply]
  have hF₀ : F 0 = a t := by
    change P (e.symm (E₀ 0)) = a t
    rw [map_zero,map_zero,hP,← hsa']
  have hFsrc : (0 : ℝ × ℝ) ∈ F.source := by
    refine ⟨Set.mem_univ _,?_⟩
    change e.symm (E₀ 0) ∈ P.source
    rwa [map_zero,map_zero]
  let O := (F.source ∩ F ⁻¹' (W : Set M)) ∩
    (((H ∘ E₀) ⁻¹' ball (0 : ℂ) r ∩ E₀ ⁻¹' H.source) ∩ (time ∘ Prod.fst) ⁻¹' Ioo (0 : ℝ) δ)
  have hC : Continuous H := by
    change Continuous (fun z : ℂ => ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) * Complex.exp z)
    exact continuous_const.mul Complex.continuous_exp
  have hO : IsOpen O := (F.isOpen_inter_preimage W.isOpen).inter
    (((isOpen_ball.preimage (hC.comp E₀.continuous)).inter (H.open_source.preimage E₀.continuous)).inter
      (isOpen_Ioo.preimage (hTimeC.comp continuous_fst)))
  have hO₀ : (0 : ℝ × ℝ) ∈ O := by
    refine ⟨⟨hFsrc,?_⟩,⟨⟨?_,?_⟩,?_⟩⟩
    · change F 0 ∈ W
      rwa [hF₀]
    · change H (E₀ 0) ∈ ball (0 : ℂ) r
      rw [map_zero,hH]
      exact s.property
    · change E₀ 0 ∈ H.source
      rw [map_zero]
      exact rayCircleCrossingChart_zero_source ρ θ hρ
    · change time 0 ∈ Ioo (0 : ℝ) δ
      rwa [hTime₀]
  obtain ⟨R,hR,hBox⟩ := exists_square_subset hO hO₀
  have hAxis : ∀ z ∈ square R, F z ∈ Set.range a → z.2 = 0 := by
    intro z hz
    rintro ⟨w,hw⟩
    have hwW : a w ∈ W := hw.symm ▸ (hBox hz).1.2
    have hwV : w.down.val ∈ Ioo (0 : ℝ) δ := hWT w hwW
    obtain ⟨y,hy,hya⟩ := hRay w.down.val hwV
    have hy' : a w = u y := hya
    have hFz := hF z (hBox hz).2.1.1
    have hSame := congrArg Subtype.val (hOpen.injective (hFz.symm.trans (hw.symm.trans hy')))
    let r' := w.down.val ^ ((m : ℝ)⁻¹) * A
    have hr' : 0 < r' := mul_pos (Real.rpow_pos_of_pos hwV.1 _) hA
    have hEq : H (E₀ z) = intervalBranchRay m k r' := hSame.trans hy
    have hX := rayCircleCrossingChart_ray_inverse ρ θ r' hρ hr' (E₀ z) (hBox hz).2.1.2 hEq
    have hIm := congrArg Complex.im hX
    change z.2 = ((Real.log (r'/ρ) : ℝ) : ℂ).im at hIm
    rw [Complex.ofReal_im] at hIm
    exact hIm
  have hAxisPath (v : ℝ) (hv : v ∈ Icc (-R) R) :
      ∃ hv : time v ∈ Icc (0 : ℝ) 1, F (v,0) = a (ULift.up ⟨time v,hv⟩) := by
    have hvB : (v, (0 : ℝ)) ∈ square R := ⟨hv,⟨(neg_lt_zero.mpr hR).le,hR.le⟩⟩
    have htV : time v ∈ Ioo (0 : ℝ) δ := (hBox hvB).2.2
    obtain ⟨y,hy,hya⟩ := hRay (time v) htV
    have hRad : time v ^ ((m : ℝ)⁻¹) * A = ρ * Real.exp v := by
      change ((ρ * Real.exp v / A)^m) ^ ((m : ℝ)⁻¹) * A = _
      rw [Real.pow_rpow_inv_natCast (hTimePos v).le hm,div_mul_cancel₀ _ hA.ne']
    have hHw : H (E₀ (v,0)) = y.val := by
      have he : E₀ (v,0) = (v : ℂ) := by simp [E₀,Complex.equivRealProdCLM_symm_apply]
      rw [he,hy,hRad,rayCircleCrossingChart_real,intervalBranchRay]
      rfl
    refine ⟨⟨htV.1.le,htV.2.le.trans hδ₁⟩,?_⟩
    exact (hF (v,0) (hBox hvB).2.1.1).trans
      ((congrArg u (Subtype.ext hHw)).trans hya.symm)
  refine ⟨t,F,R,time,hR,hF₀,fun z hz => (hBox hz).1.1,hAxis,?_,hTimeC,hTimeStrict,hAxisPath,?_,?_,?_⟩
  · intro v hv hv₁ s h
    obtain ⟨z,hz,he⟩ := h
    exact hWDeck v hv hv₁ s (he ▸ (hBox hz).1.2)
  · intro z hz w hw
    obtain ⟨hVal,hAxisPt⟩ := hAxisPath z.1 hz.1
    have hY := hAxis z hz ⟨w,hw.symm⟩
    have hZ : z = (z.1,0) := Prod.ext rfl hY
    have hW := hw.symm.trans ((congrArg F hZ).trans hAxisPt)
    have hBase := congrArg (schemeComplexPoints.map (compactPeriodProjectionOver b p hp)) hW
    rw [ha w,ha (ULift.up ⟨time z.1,hVal⟩)] at hBase
    exact Complex.ofReal_injective (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hσ)
      (add_left_cancel (finiteParameterPoint_injective hBase)))
  · let q := (ρ : ℂ) * Complex.exp ((θ : ℂ)*Complex.I)
    have hq : q ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hρ.ne') (Complex.exp_ne_zero _)
    have hqRad : ‖q‖ = ρ := by
      change ‖(ρ : ℂ) * Complex.exp ((θ : ℂ)*Complex.I)‖ = _
      rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ]
    have hqS : q = s.val := by
      have he := hH
      rw [rayCircleCrossingChart_apply,Complex.exp_zero,mul_one] at he
      exact he
    have hqr : ‖q‖ < r := by rw [hqS]; exact mem_ball_zero_iff.mp s.property
    refine ⟨q,hq,hqRad,hqr,⟨k,hk,hParity,?_⟩,?_⟩
    · rw [hqRad]
      rfl
    · intro z hz
      have hModel : q * Complex.exp ((z.1 : ℂ) + (z.2 : ℂ)*Complex.I) = H (E₀ z) := by
        rw [rayCircleCrossingChart_apply]
        simp only [q,unitDirection,E₀,Complex.equivRealProdCLM_symm_apply]
      refine ⟨hModel ▸ (hBox hz).2.1.1,?_⟩
      exact (hF z (hBox hz).2.1.1).trans (congrArg u (Subtype.ext hModel.symm))
  · let P' := planeCoordinates.toOpenPartialHomeomorph.trans F
    have hP'₀ : (0 : TransverseSquareOrientation.RealPlane) ∈ P'.source := ⟨Set.mem_univ _,hFsrc⟩
    have hP' : P' 0 = a t := hF₀
    have hPA : P 0 = a t := hP.trans hsa'.symm
    have hO : (openPartialLocalHomologyIsoTo (X := TopCat.of E)
        (Y := TopCat.of M) P 0 (a t) hP₀ hPA (2*n)).hom
          ((complexNormalTopLocalHomologyEquiv n).symm 1) =
        complexCanonicalLocalClass (p := n) (show M from a t) := by
      generalize a t = y at hsa' hPA ⊢
      cases hsa'
      exact hOrientation
    exact ⟨hP'₀,hP',polarBox_standardLocalClass_transport_dim n (nativeDimension_eq_one b p hp)
      (TopCat.of M) (a t) e P hP₀ hPA (complexCanonicalLocalClass (p := n) (show M from a t)) hO hP'₀ hP'⟩

#print axioms exists_compactPeriod_straightLift_polarBox

end

end MumfordUpstream.CyclicPeriodCompactCurve
