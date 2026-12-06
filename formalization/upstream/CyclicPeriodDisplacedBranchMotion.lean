import MumfordUpstream.CyclicPeriodDisplacedBase
import MumfordUpstream.PeriodBranchRootMotion

/-! The actual lifted displacement has a signed angular motion in
either chosen native endpoint chart. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Set Metric Topology Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev X := schemeComplexPoints (compactPeriodOver b p hp)

/-- A transverse slice near an endpoint stays in the same native
branch disk. The direction of the uniformizer is transported by
the divided principal argument of the actual base slope. -/
theorem compactPeriod_liftedSquare_endpoint_angle_motion
    (i : IncidenceIndex) (F : C(closedIntervalSquare,X b p hp))
    (σ ε : ℝ) (hσ : σ ≠ 0) (hε : 0 < ε)
    (hProj : ∀ s : closedIntervalSquare, s.val.1 ≤ 1/2 →
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (F s) =
        finiteParameterPoint (p i+(s.val.1 : ℂ)*(σ+((ε*s.val.2 : ℝ) : ℂ)*Complex.I)))
    {r : ℝ} (hr : 0 < r) (u : C(ball (0 : ℂ) r,X b p hp)) (hu : IsOpenEmbedding u)
    (hU : ∀ w : ball (0 : ℂ) r,
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (u w) =
        finiteParameterPoint (branchParameter b p i w.val))
    (hCorner : F ⟨(0,0),⟨by simp,by simp⟩⟩ = u ⟨0,mem_ball_self hr⟩) :
    ∃ (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ < 1/2),
      ∀ t : Ioc (0 : ℝ) δ, ∃ w : C(Icc (0 : ℝ) δ,ball (0 : ℂ) r),
        (∀ v : Icc (0 : ℝ) δ, F ⟨(t.val,v.val),⟨
          ⟨t.property.1.le,t.property.2.trans (show δ ≤ 1 by linarith)⟩,
          ⟨v.property.1,v.property.2.trans (show δ ≤ 1 by linarith)⟩⟩⟩ = u (w v)) ∧
        ∀ v : Icc (0 : ℝ) δ,
          let v₀ : Icc (0 : ℝ) δ := ⟨0,le_rfl,by linarith⟩
          let angle := (1+((ε*v.val/σ : ℝ) : ℂ)*Complex.I).arg/(ramificationIndex b i : ℝ)
          (w v).val/(‖(w v).val‖ : ℂ) =
            ((w v₀).val/(‖(w v₀).val‖ : ℂ))*unitDirection angle ∧
          (0 < v.val → (0 < σ → 0 < angle) ∧ (σ < 0 → angle < 0)) := by
  let s₀ : closedIntervalSquare := ⟨(0,0),⟨by simp,by simp⟩⟩
  have hMem₀ : F s₀ ∈ range u := ⟨⟨0,mem_ball_self hr⟩,hCorner.symm⟩
  have hOpen : IsOpen (F ⁻¹' range u) := hu.isOpen_range.preimage F.continuous
  obtain ⟨d,hd,hBall⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hMem₀)
  let δ := min (d/2) (1/4)
  have hδ : 0 < δ := lt_min (half_pos hd) (by norm_num)
  have hδD : δ < d := (min_le_left _ _).trans_lt (half_lt_self hd)
  have hδ₁ : δ < 1/2 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨δ,hδ,hδ₁,?_⟩
  intro t
  let V := Icc (0 : ℝ) δ
  let S (v : V) : closedIntervalSquare :=
    ⟨(t.val,v.val),⟨⟨t.property.1.le,t.property.2.trans (by linarith)⟩,
      ⟨v.property.1,v.property.2.trans (by linarith)⟩⟩⟩
  have hS : Continuous S := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
  have hSrange (v : V) : F (S v) ∈ range u := by
    apply hBall
    rw [mem_ball,Subtype.dist_eq,Prod.dist_eq]
    apply max_lt
    · change dist t.val 0 < d
      rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos t.property.1]
      exact t.property.2.trans_lt hδD
    · change dist v.val 0 < d
      rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg v.property.1]
      exact v.property.2.trans_lt hδD
  let h := hu.toHomeomorph
  let w : C(V,ball (0 : ℂ) r) :=
    ⟨fun v => h.symm ⟨F (S v),hSrange v⟩,
      h.symm.continuous.comp ((F.continuous.comp hS).subtype_mk hSrange)⟩
  have hFw (v : V) : F (S v) = u (w v) :=
    (congrArg Subtype.val (h.apply_symm_apply ⟨F (S v),hSrange v⟩)).symm
  refine ⟨w,hFw,?_⟩
  let v₀ : V := ⟨0,le_rfl,hδ.le⟩
  let f (v : V) : ℂ := (t.val : ℂ)*(σ+((ε*v.val : ℝ) : ℂ)*Complex.I)
  have hF : Continuous f := by dsimp [f]; fun_prop
  have hf₀ : f v₀ = (t.val : ℂ)*(σ : ℂ) := by simp [f,v₀]
  have hfNe : f v₀ ≠ 0 := by
    rw [hf₀]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr t.property.1.ne') (Complex.ofReal_ne_zero.mpr hσ)
  have hRatio (v : V) : f v/f v₀ = 1+((ε*v.val/σ : ℝ) : ℂ)*Complex.I := by
    rw [hf₀]
    dsimp only [f]
    push_cast
    have ha : (t.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr t.property.1.ne'
    have hs : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
    field_simp <;> ring
  have hRight (v : V) : 0 < (f v/f v₀).re := by simp [hRatio,Complex.mul_re]
  have hP (v : V) : schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (u (w v)) =
      finiteParameterPoint (p i+f v) :=
    (congrArg (schemeComplexPoints.map (compactPeriodProjectionOver b p hp)) (hFw v).symm).trans
      (hProj (S v) (t.property.2.trans hδ₁.le))
  letI : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  intro v
  dsimp only
  have hMotion := compactPeriod_branchChart_direction_relative b p hp i u hU w w.continuous
    f hF v₀ hfNe hRight hP v
  rw [hRatio] at hMotion
  refine ⟨hMotion,?_⟩
  intro hV
  have hm : ramificationIndex b i ≠ 0 := by have := ramificationIndex_ge_two b i; omega
  have hIm : (1+((ε*v.val/σ : ℝ) : ℂ)*Complex.I).im = ε*v.val/σ := by simp [Complex.mul_im]
  constructor
  · intro hσ₀
    apply principal_branch_root_angle_pos _ hm
    rw [hIm]
    exact div_pos (mul_pos hε hV) hσ₀
  · intro hσ₀
    apply principal_branch_root_angle_neg _ hm
    rw [hIm]
    exact div_neg_of_pos_of_neg (mul_pos hε hV) hσ₀

/-- A clipped segment of the displaced lift misses the full original
real lift, by their projections on the native base. -/
theorem compactPeriod_displaced_middle_disjoint_real
    (a c : TopCat.I ⟶ schemePointSpace (compactPeriodOver b p hp))
    (A σ ε v : ℝ) (hε : 0 < ε) (hv : 0 < v)
    (ha : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a t) =
      finiteParameterPoint ((A : ℂ)+(t.down.val : ℂ)*σ))
    (hc : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (c t) =
      finiteParameterPoint (displacedRealInterval A σ ε (t.down.val,v)))
    (s t : unitInterval) (hs : 0 < s.val) (ht : t.val < 1) (hST : s ≤ t) :
    Disjoint (range a) (range (affineTimePath s t ≫ c)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨u,rfl⟩ ⟨w,hw⟩
  let w' := affineTimePath s t w
  have hProj := congrArg (schemeComplexPoints.map (compactPeriodProjectionOver b p hp)) hw
  change schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (c w') =
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a u) at hProj
  rw [hc,ha] at hProj
  have hEq := congrArg Complex.im (finiteParameterPoint_injective hProj)
  have hReal : ((A : ℂ)+(u.down.val : ℂ)*σ).im = 0 := by simp [Complex.mul_im]
  rw [hReal] at hEq
  have hTime : w'.down.val ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨h₁,h₂⟩ := affineTimePath_between s t hST w
    change s.val ≤ w'.down.val at h₁
    change w'.down.val ≤ t.val at h₂
    exact ⟨hs.trans_le h₁,h₂.trans_lt ht⟩
  exact (displacedRealInterval_im_pos A σ ε w'.down.val v hε hTime hv).ne' hEq

/-- The first half of a horizontal slice is still an actual singular
edge; the affine reparameterization places its endpoint at time one. -/
def liftedSquareFirstHalfEdge (F : C(closedIntervalSquare,X b p hp))
    (v : unitInterval) : TopCat.I ⟶ schemePointSpace (compactPeriodOver b p hp) :=
  TopCat.ofHom ⟨fun t => F ⟨(t.down.val/2,v.val),⟨
      ⟨div_nonneg t.down.property.1 (by norm_num),by linarith [t.down.property.2]⟩,v.property⟩⟩,
    F.continuous.comp ((((continuous_subtype_val.comp continuous_uliftDown).div_const _).prodMk
      continuous_const).subtype_mk _)⟩

private theorem normalized_ray_real_mul (x : ℝ) (hx : 0 < x) (z : ℂ) :
    (x:ℂ)*z/(‖(x:ℂ)*z‖ : ℂ) = z/(‖z‖ : ℂ) := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx,Complex.ofReal_mul]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hx.ne')

/-- The actual initial rays of the bottom edge and a displaced
horizontal slice have the specified angular difference. The
directions hold throughout short initial edges, so they also
hold when those edges are cut at one common radius. -/
theorem exists_compactPeriod_displaced_endpoint_ray_pair
    (i : IncidenceIndex) (F : C(closedIntervalSquare,X b p hp))
    (σ ε : ℝ) (hσ : σ ≠ 0) (hε : 0 < ε)
    (hProj : ∀ s : closedIntervalSquare, s.val.1 ≤ 1/2 →
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (F s) =
        finiteParameterPoint (p i+(s.val.1 : ℂ)*(σ+((ε*s.val.2 : ℝ) : ℂ)*Complex.I)))
    {r : ℝ} (hr : 0 < r) (u : C(ball (0 : ℂ) r,X b p hp)) (hu : IsOpenEmbedding u)
    (hU : ∀ w : ball (0 : ℂ) r,
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (u w) =
        finiteParameterPoint (branchParameter b p i w.val))
    (hSide : ∀ v : unitInterval, F ⟨(0,v.val),⟨by simp,v.property⟩⟩ = u ⟨0,mem_ball_self hr⟩) :
    ∃ (δ : ℝ) (hδ : 0 < δ) (hδ₁ : δ < 1/2),
      ∀ v : Ioc (0 : ℝ) δ,
        let m := ramificationIndex b i
        let v' : unitInterval := ⟨v.val,⟨v.property.1.le,v.property.2.trans (by linarith)⟩⟩
        let p₀ := liftedSquareFirstHalfEdge b p hp F 0
        let p₁ := liftedSquareFirstHalfEdge b p hp F v'
        ∃ (d₀ d₁ : ℝ) (h₀ : 0 < d₀) (h₁ : 0 < d₁) (h₀' : d₀ ≤ 1) (h₁' : d₁ ≤ 1)
          (q₀ q₁ : ℂ),
          q₀^m = (σ : ℂ)/2 ∧
          q₁^m = (σ+((ε*v.val : ℝ) : ℂ)*Complex.I)/2 ∧
          q₁/(‖q₁‖ : ℂ) = (q₀/(‖q₀‖ : ℂ))*unitDirection
            ((1+((ε*v.val/σ : ℝ) : ℂ)*Complex.I).arg/(m : ℝ)) ∧
          (∀ t (ht : t ∈ Ioo (0 : ℝ) d₀), ∃ z : ball (0 : ℂ) r,
            z.val = (t^((m : ℝ)⁻¹) : ℝ)*q₀ ∧
              p₀ (ULift.up ⟨t,⟨ht.1.le,ht.2.le.trans h₀'⟩⟩) = u z) ∧
          ∀ t (ht : t ∈ Ioo (0 : ℝ) d₁), ∃ z : ball (0 : ℂ) r,
            z.val = (t^((m : ℝ)⁻¹) : ℝ)*q₁ ∧
              p₁ (ULift.up ⟨t,⟨ht.1.le,ht.2.le.trans h₁'⟩⟩) = u z := by
  obtain ⟨δ,hδ,hδ₁,hMotion⟩ := compactPeriod_liftedSquare_endpoint_angle_motion b p hp
    i F σ ε hσ hε hProj hr u hu hU (hSide 0)
  refine ⟨δ,hδ,hδ₁,?_⟩
  intro v
  dsimp only
  let m := ramificationIndex b i
  have hm : m ≠ 0 := by have := ramificationIndex_ge_two b i; omega
  let v' : unitInterval := ⟨v.val,⟨v.property.1.le,v.property.2.trans (by linarith)⟩⟩
  have hSlope (s : unitInterval) (t : TopCat.I) : schemeComplexPoints.map
        (compactPeriodProjectionOver b p hp) (liftedSquareFirstHalfEdge b p hp F s t) =
      finiteParameterPoint (p i+(t.down.val : ℂ)*((σ+((ε*s.val : ℝ) : ℂ)*Complex.I)/2)) := by
    let x : closedIntervalSquare := ⟨(t.down.val/2,s.val),⟨
      ⟨div_nonneg t.down.property.1 (by norm_num),by linarith [t.down.property.2]⟩,s.property⟩⟩
    have hx : x.val.1 ≤ 1/2 := by change t.down.val/2 ≤ 1/2; linarith [t.down.property.2]
    refine (hProj x hx).trans (congrArg finiteParameterPoint ?_)
    change p i+((t.down.val/2 : ℝ):ℂ)*(σ+((ε*s.val : ℝ):ℂ)*Complex.I) = _
    push_cast
    ring
  have hp₀ (s : unitInterval) : liftedSquareFirstHalfEdge b p hp F s 0 = u ⟨0,mem_ball_self hr⟩ := by
    let t₀ : closedIntervalSquare := ⟨((0:ℝ)/2,s.val),⟨by norm_num,s.property⟩⟩
    let t₁ : closedIntervalSquare := ⟨(0,s.val),⟨by simp,s.property⟩⟩
    have he : t₀ = t₁ := Subtype.ext (Prod.ext (zero_div (2:ℝ)) rfl)
    change F t₀ = _
    exact (congrArg (fun x : closedIntervalSquare => F x) he).trans (hSide s)
  have hBase (t : TopCat.I) : schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
      (liftedSquareFirstHalfEdge b p hp F 0 t) =
      finiteParameterPoint (p i+(t.down.val : ℂ)*((σ:ℂ)/2)) := by
    simpa using hSlope 0 t
  obtain ⟨d₀,h₀,h₀',q₀,hq₀,hRay₀⟩ :=
    compactPeriodStraightInterval_follows_branch_ray b p hp i hr u hu hU
      (liftedSquareFirstHalfEdge b p hp F 0) (hp₀ 0) ((σ:ℂ)/2) hBase
  obtain ⟨d₁,h₁,h₁',q₁,hq₁,hRay₁⟩ :=
    compactPeriodStraightInterval_follows_branch_ray b p hp i hr u hu hU
      (liftedSquareFirstHalfEdge b p hp F v') (hp₀ v') _ (hSlope v')
  refine ⟨d₀,d₁,h₀,h₁,h₀',h₁',q₀,q₁,hq₀,hq₁,?_,hRay₀,hRay₁⟩
  let τ := min (min d₀ d₁) δ / 2
  have hMin : 0 < min (min d₀ d₁) δ := lt_min (lt_min h₀ h₁) hδ
  have hτ : 0 < τ := half_pos hMin
  have hτ₀ : τ < d₀ := (half_lt_self hMin).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hτ₁ : τ < d₁ := (half_lt_self hMin).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hτδ : τ/2 ≤ δ :=
    (half_lt_self hτ).le.trans ((half_lt_self hMin).le.trans (min_le_right _ _))
  let s : Ioc (0 : ℝ) δ := ⟨τ/2,half_pos hτ,hτδ⟩
  obtain ⟨w,hw,hAngle⟩ := hMotion s
  let v₀ : Icc (0 : ℝ) δ := ⟨0,le_rfl,hδ.le⟩
  let v₁ : Icc (0 : ℝ) δ := ⟨v.val,v.property.1.le,v.property.2⟩
  obtain ⟨z₀,hz₀,hP₀⟩ := hRay₀ τ ⟨hτ,hτ₀⟩
  obtain ⟨z₁,hz₁,hP₁⟩ := hRay₁ τ ⟨hτ,hτ₁⟩
  have hZ₀ : w v₀ = z₀ := hu.injective ((hw v₀).symm.trans hP₀)
  have hZ₁ : w v₁ = z₁ := hu.injective ((hw v₁).symm.trans hP₁)
  have h θ := (hAngle θ).1
  have hA := h v₁
  rw [hZ₀,hZ₁,hz₀,hz₁,normalized_ray_real_mul _ (Real.rpow_pos_of_pos hτ _),
    normalized_ray_real_mul _ (Real.rpow_pos_of_pos hτ _)] at hA
  exact hA
#print axioms compactPeriod_liftedSquare_endpoint_angle_motion
#print axioms compactPeriod_displaced_middle_disjoint_real
#print axioms exists_compactPeriod_displaced_endpoint_ray_pair

end

end MumfordUpstream.CyclicPeriodCompactCurve
