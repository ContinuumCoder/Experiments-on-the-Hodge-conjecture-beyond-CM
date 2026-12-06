import MumfordUpstream.CyclicPeriodLiftedBranchRay
import MumfordUpstream.CyclicBranchDiskReplacement
import MumfordUpstream.RelativeIntervalSubdivision

/-! The native straight lift meets every sufficiently small cutting
circle at the explicit positive parameter of its branch ray. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Metric Set Topology Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

theorem branchCutTime_spec {m : ℕ} (hm : m ≠ 0) {d s ρ : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hρ : 0 < ρ) (h : ρ < d^((m : ℝ)⁻¹) * s) :
    let t := (ρ / s)^m
    t ∈ Ioo (0 : ℝ) d ∧ t^((m : ℝ)⁻¹) * s = ρ := by
  let t := (ρ/s)^m
  have hM : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hx : 0 < ρ/s := div_pos hρ hs
  have hlt : ρ/s < d^((m : ℝ)⁻¹) := (div_lt_iff₀ hs).mpr h
  have hpow : (d^((m : ℝ)⁻¹))^m = d := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hd.le,inv_mul_cancel₀ hM,Real.rpow_one]
  refine ⟨⟨pow_pos hx _,?_⟩,?_⟩
  · exact (pow_lt_pow_left₀ hlt hx.le hm).trans_eq hpow
  · change ((ρ/s)^m)^((m : ℝ)⁻¹) * s = ρ
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, mul_inv_cancel₀ hM, Real.rpow_one,
      div_mul_cancel₀ _ hs.ne']

/-- Each sufficiently small radius gives a genuine cut point of the
original singular edge, on its prescribed ray of the chosen
open branch chart. The time is strictly between the endpoints. -/
theorem exists_compactPeriodStraightInterval_radius_cut
    (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (i : IncidenceIndex) {r : ℝ} (hr : 0 < r)
    (u : C(ball (0 : ℂ) r, schemeComplexPoints (compactPeriodOver b p hp)))
    (hOpen : IsOpenEmbedding u)
    (hProj : ∀ s : ball (0 : ℂ) r,
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (u s) =
        finiteParameterPoint (branchParameter b p i s.val))
    (a : TopCat.I ⟶ schemePointSpace (compactPeriodOver b p hp))
    (ha₀ : a 0 = u ⟨0,mem_ball_self hr⟩)
    (σ : ℝ) (hσ : σ ≠ 0)
    (ha : ∀ t : TopCat.I,
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a t) =
        finiteParameterPoint (p i + (t.down.val : ℂ) * σ)) :
    let m := ramificationIndex b i
    ∃ (d s : ℝ), 0 < d ∧ d ≤ r ∧ 0 < s ∧
      ∃ k < 2*m, (-1 : ℂ)^k = (if 0 < σ then 1 else -1) ∧
        ∀ ρ (hρ : 0 < ρ) (hρd : ρ < d),
          ∃ hIn : |ρ| < r, ∃ t : TopCat.I,
            t.down.val = (ρ/s)^m ∧ 0 < t.down.val ∧ t.down.val < 1 ∧
            a t = u (branchRayTip r ρ hIn m k) ∧
            ∀ v : TopCat.I, v.down.val ≤ t.down.val → a v ∈ Set.range u := by
  dsimp only
  let m := ramificationIndex b i
  have hm : m ≠ 0 := by have := ramificationIndex_ge_two b i; omega
  obtain ⟨δ,hδ,hδ₁,s,hs,k,hk,hParity,hRay⟩ :=
    compactPeriodStraightInterval_ordered_branch_ray b p hp i hr u hOpen hProj a ha₀ σ hσ ha
  let d := min r (δ^((m : ℝ)⁻¹) * s)
  have hd : 0 < d := lt_min hr (mul_pos (Real.rpow_pos_of_pos hδ _) hs)
  have hdr : d ≤ r := min_le_left _ _
  refine ⟨d,s,hd,hdr,hs,k,hk,hParity,?_⟩
  intro ρ hρ hρd
  have hρr : |ρ| < r := by rw [abs_of_pos hρ]; exact hρd.trans_le hdr
  have hRadius : ρ < δ^((m : ℝ)⁻¹) * s := hρd.trans_le (min_le_right _ _)
  obtain ⟨hTime,hValue⟩ := branchCutTime_spec hm hδ hs hρ hRadius
  let t₀ := (ρ/s)^m
  let t : TopCat.I := ULift.up ⟨t₀,hTime.1.le,hTime.2.le.trans hδ₁⟩
  obtain ⟨v,hv,hb⟩ := hRay t₀ hTime
  refine ⟨hρr,t,rfl,hTime.1,hTime.2.trans_le hδ₁,?_,?_⟩
  · have he : v = branchRayTip r ρ hρr m k := by
      apply Subtype.ext
      change v.val = intervalBranchRay m k ρ
      rw [hv]
      exact congrArg (intervalBranchRay m k) hValue
    exact hb.trans (congrArg u he)
  · intro w hw
    by_cases hZero : w.down.val = 0
    · have hW : w = 0 := congrArg ULift.up (Subtype.ext hZero)
      rw [hW,ha₀]
      exact Set.mem_range_self _
    · have hW : w.down.val ∈ Ioo 0 δ :=
        ⟨lt_of_le_of_ne w.down.property.1 (Ne.symm hZero),hw.trans_lt hTime.2⟩
      obtain ⟨z,_,hz⟩ := hRay w.down.val hW
      exact ⟨z,hz.symm⟩

/-- A straight lift with a nonreal slope also meets every sufficiently
small cutting circle on a single ray in the actual branch disk. -/
theorem exists_compactPeriodStraightInterval_complex_radius_cut
    (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (i : IncidenceIndex) {r : ℝ} (hr : 0 < r)
    (u : C(ball (0 : ℂ) r, schemeComplexPoints (compactPeriodOver b p hp)))
    (hOpen : IsOpenEmbedding u)
    (hProj : ∀ s : ball (0 : ℂ) r,
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (u s) =
        finiteParameterPoint (branchParameter b p i s.val))
    (a : TopCat.I ⟶ schemePointSpace (compactPeriodOver b p hp))
    (ha₀ : a 0 = u ⟨0,mem_ball_self hr⟩)
    (σ : ℂ) (hσ : σ ≠ 0)
    (ha : ∀ t : TopCat.I,
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a t) =
        finiteParameterPoint (p i + (t.down.val : ℂ) * σ)) :
    let m := ramificationIndex b i
    ∃ (d s : ℝ) (v : ℂ), 0 < d ∧ d ≤ r ∧ 0 < s ∧ ‖v‖ = 1 ∧
      s^m = ‖σ‖ ∧ v^m = σ/(‖σ‖ : ℂ) ∧
      ∀ ρ (hρ : 0 < ρ) (hρd : ρ < d),
        ∃ hIn : (ρ : ℂ)*v ∈ ball (0 : ℂ) r, ∃ t : TopCat.I,
          t.down.val = (ρ/s)^m ∧ 0 < t.down.val ∧ t.down.val < 1 ∧
          a t = u ⟨(ρ : ℂ)*v,hIn⟩ ∧
          ∀ w : TopCat.I, w.down.val ≤ t.down.val → a w ∈ Set.range u := by
  dsimp only
  let m := ramificationIndex b i
  have hm : m ≠ 0 := by have := ramificationIndex_ge_two b i; omega
  obtain ⟨δ,hδ,hδ₁,η,hη,hRay⟩ :=
    compactPeriodStraightInterval_follows_branch_ray b p hp i hr u hOpen hProj a ha₀ σ ha
  have hη₀ : η ≠ 0 := by
    intro h
    apply hσ
    rw [← hη,h,zero_pow hm]
  let s := ‖η‖
  have hs : 0 < s := norm_pos_iff.mpr hη₀
  let v := η/(s : ℂ)
  have hV : ‖v‖ = 1 := by
    change ‖η/(s : ℂ)‖ = 1
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
    exact div_self hs.ne'
  have hS : s^m = ‖σ‖ := by rw [← hη,norm_pow]
  have hVS : v^m = σ/(‖σ‖ : ℂ) := by
    change (η/(s : ℂ))^m = _
    rw [div_pow,hη,← Complex.ofReal_pow,hS]
  let d := min r (δ^((m : ℝ)⁻¹)*s)
  have hd : 0 < d := lt_min hr (mul_pos (Real.rpow_pos_of_pos hδ _) hs)
  refine ⟨d,s,v,hd,min_le_left _ _,hs,hV,hS,hVS,?_⟩
  intro ρ hρ hρd
  have hρr : ρ < r := hρd.trans_le (min_le_left _ _)
  have hIn : (ρ : ℂ)*v ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ,hV,mul_one]
    exact hρr
  obtain ⟨hTime,hValue⟩ := branchCutTime_spec hm hδ hs hρ
    (hρd.trans_le (min_le_right _ _))
  let t₀ := (ρ/s)^m
  let t : TopCat.I := ULift.up ⟨t₀,hTime.1.le,hTime.2.le.trans hδ₁⟩
  obtain ⟨w,hw,haW⟩ := hRay t₀ hTime
  have hEq : w.val = (ρ : ℂ)*v := by
    rw [hw]
    have hRad : t₀^((m : ℝ)⁻¹) = ρ/s := by
      exact (eq_div_iff hs.ne').mpr hValue
    rw [hRad,Complex.ofReal_div]
    change (ρ : ℂ)/(s : ℂ)*η = (ρ : ℂ)*(η/(s : ℂ))
    ring
  refine ⟨hIn,t,rfl,hTime.1,hTime.2.trans_le hδ₁,haW.trans (congrArg u (Subtype.ext hEq)),?_⟩
  intro w' hw'
  by_cases hZero : w'.down.val = 0
  · have hW : w' = 0 := congrArg ULift.up (Subtype.ext hZero)
    rw [hW,ha₀]
    exact Set.mem_range_self _
  · have hW : w'.down.val ∈ Ioo 0 δ :=
      ⟨lt_of_le_of_ne w'.down.property.1 (Ne.symm hZero),hw'.trans_lt hTime.2⟩
    obtain ⟨z,_,hz⟩ := hRay w'.down.val hW
    exact ⟨z,hz.symm⟩

/-- An initial subpath whose image is contained in the chart factors
through an actual singular edge of its uniformizer disk. -/
theorem compactPeriod_radius_cut_chart_path
    {X : TopCat.{0}} {r : ℝ} (u : TopCat.of (Metric.ball (0 : ℂ) r) ⟶ X)
    (hU : IsOpenEmbedding u) (a : TopCat.I ⟶ X) (t : TopCat.I)
    (hA : ∀ w : TopCat.I, w.down.val ≤ t.down.val → a w ∈ Set.range u) :
    ∃ l : TopCat.I ⟶ TopCat.of (Metric.ball (0 : ℂ) r),
      affineTimePath 0 t.down ≫ a = l ≫ u ∧
      u (l 0) = a 0 ∧ u (l 1) = a t := by
  let e := hU.toHomeomorph
  let b := affineTimePath 0 t.down ≫ a
  have hB (w : TopCat.I) : b w ∈ Set.range u :=
    hA (affineTimePath 0 t.down w) (affineTimePath_between 0 t.down bot_le w).2
  let l : TopCat.I ⟶ TopCat.of (Metric.ball (0 : ℂ) r) :=
    TopCat.ofHom ⟨fun w => e.symm ⟨b w,hB w⟩,
      e.symm.continuous.comp (b.hom.continuous.subtype_mk hB)⟩
  have hEq (w : TopCat.I) : u (l w) = b w := congrArg Subtype.val (e.apply_symm_apply ⟨b w,hB w⟩)
  refine ⟨l,TopCat.ext (fun w => (hEq w).symm),?_,?_⟩
  · rw [hEq]
    change a (affineTimePath 0 t.down 0) = a 0
    rw [(affineTimePath_endpoint 0 t.down).1]
    rfl
  · rw [hEq]
    change a (affineTimePath 0 t.down 1) = a t
    rw [(affineTimePath_endpoint 0 t.down).2]
    rfl

#print axioms exists_compactPeriodStraightInterval_radius_cut
#print axioms exists_compactPeriodStraightInterval_complex_radius_cut
#print axioms compactPeriod_radius_cut_chart_path

end

end MumfordUpstream.CyclicPeriodCompactCurve
