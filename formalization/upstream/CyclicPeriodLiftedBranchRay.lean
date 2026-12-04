import MumfordUpstream.CyclicPeriodRealBranchRays
import MumfordUpstream.CyclicPeriodCompactIntervalCycle
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The local argument of an actual lifted interval is constant in the
finite branch coordinate. This identifies the lifted edges with their
specific rays on the compact normalization. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Filter Metric Set Topology Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

/-- A lifted half-interval with positive radial parameter follows one
fixed ray near the branch point. The angle factor has the prescribed
ramification power. The path here is the original compact singular edge. -/
theorem compactPeriodInterval_follows_branch_ray
    (i : IncidenceIndex) {r : ℝ} (hr : 0 < r)
    (u : C(ball (0 : ℂ) r, schemeComplexPoints (compactPeriodOver b p hp)))
    (hOpen : IsOpenEmbedding u)
    (hProj : ∀ s : ball (0 : ℂ) r,
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (u s) =
        finiteParameterPoint (branchParameter b p i s.val))
    (a : TopCat.I ⟶ schemePointSpace (compactPeriodOver b p hp))
    (ha₀ : a 0 = u ⟨0,mem_ball_self hr⟩)
    (ρ : ℝ → ℝ) (hρ : Continuous ρ) (hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ρ t)
    (σ : ℂ)
    (ha : ∀ t : TopCat.I,
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a t) =
        finiteParameterPoint (p i + (ρ t.down.val : ℂ) ^ ramificationIndex b i * σ)) :
    ∃ (δ : ℝ) (_hδ : 0 < δ) (hδ₁ : δ ≤ 1) (η : ℂ),
      η ^ ramificationIndex b i = σ ∧
      ∀ t (ht : t ∈ Ioo (0 : ℝ) δ),
        ∃ s : ball (0 : ℂ) r,
          s.val = (ρ t : ℂ) * η ∧
          a (ULift.up ⟨t, ⟨ht.1.le,ht.2.le.trans hδ₁⟩⟩) = u s := by
  let m := ramificationIndex b i
  have hm : m ≠ 0 := by have := ramificationIndex_ge_two b i; omega
  let f (t : unitInterval) := a (ULift.up t)
  have hf : Continuous f := a.hom.continuous.comp continuous_uliftUp
  have hU : IsOpen (Set.range u) := hOpen.isOpen_range
  have ha_mem : f 0 ∈ Set.range u := ⟨⟨0,mem_ball_self hr⟩,ha₀.symm⟩
  obtain ⟨δ₀,hδ₀,hδ₀U⟩ := Metric.mem_nhds_iff.mp (hf.continuousAt.preimage_mem_nhds (hU.mem_nhds ha_mem))
  let δ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ one_pos
  have hδ₁ : δ ≤ 1 := min_le_right _ _
  let V := Ioo (0 : ℝ) δ
  let j (t : V) : unitInterval := ⟨t.val,⟨t.property.1.le,t.property.2.le.trans hδ₁⟩⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hRange (t : V) : f (j t) ∈ Set.range u := by
    apply hδ₀U
    rw [Metric.mem_ball,Subtype.dist_eq]
    change dist t.val 0 < δ₀
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos t.property.1]
    exact t.property.2.trans_le (min_le_left _ _)
  let e := hOpen.toIsEmbedding.toHomeomorph
  let w (t : V) := e.symm ⟨f (j t),hRange t⟩
  have hw : Continuous w := e.symm.continuous.comp ((hf.comp hj).subtype_mk _)
  have hwu (t : V) : u (w t) = f (j t) := congrArg Subtype.val (e.apply_symm_apply _)
  have hpow (t : V) : (w t).val ^ m = (ρ t.val : ℂ)^m * σ := by
    have ht : finiteParameterPoint (branchParameter b p i (w t).val) =
        finiteParameterPoint (p i + (ρ t.val : ℂ)^m * σ) := (hProj (w t)).symm.trans (by
      rw [hwu t]
      exact ha (ULift.up (j t)))
    exact add_left_cancel (finiteParameterPoint_injective ht)
  have hρne (t : V) : (ρ t.val : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hpos t.val ⟨t.property.1,t.property.2.trans_le hδ₁⟩).ne'
  let v (t : V) : ℂ := (w t).val / (ρ t.val : ℂ)
  have hv : Continuous v := (continuous_subtype_val.comp hw).div
    (Complex.continuous_ofReal.comp (hρ.comp continuous_subtype_val)) hρne
  have hv_pow (t : V) : v t ^ m = σ := by
    change ((w t).val / (ρ t.val : ℂ)) ^ m = σ
    rw [div_pow,hpow]
    exact mul_div_cancel_left₀ σ (pow_ne_zero _ (hρne t))
  have hFin : (Set.range v).Finite := by
    apply (finite_setOfPred_isRoot (monic_X_pow_sub_C σ hm).ne_zero).subset
    rintro _ ⟨t,rfl⟩
    simpa only [Set.mem_setOf_eq, IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] using hv_pow t
  have : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hConst (t t' : V) : v t = v t' := by
    by_contra h
    exact hFin.not_infinite ((isPreconnected_range hv).infinite_of_nontrivial
      ⟨v t, Set.mem_range_self t, v t', Set.mem_range_self t', h⟩)
  let t₀ : V := ⟨δ / 2, half_pos hδ, half_lt_self hδ⟩
  refine ⟨δ,hδ,hδ₁,v t₀,hv_pow t₀,?_⟩
  intro t ht
  let s : V := ⟨t,ht⟩
  refine ⟨w s,?_,(hwu s).symm⟩
  have h := (div_eq_iff (hρne s)).mp (hConst s t₀)
  exact h.trans (mul_comm _ _)

/-- In a straight interval the radial coordinate is the positive
ramification root of the time parameter. -/
theorem compactPeriodStraightInterval_follows_branch_ray
    (i : IncidenceIndex) {r : ℝ} (hr : 0 < r)
    (u : C(ball (0 : ℂ) r, schemeComplexPoints (compactPeriodOver b p hp)))
    (hOpen : IsOpenEmbedding u)
    (hProj : ∀ s : ball (0 : ℂ) r,
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (u s) =
        finiteParameterPoint (branchParameter b p i s.val))
    (a : TopCat.I ⟶ schemePointSpace (compactPeriodOver b p hp))
    (ha₀ : a 0 = u ⟨0,mem_ball_self hr⟩)
    (σ : ℂ)
    (ha : ∀ t : TopCat.I,
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a t) =
        finiteParameterPoint (p i + (t.down.val : ℂ) * σ)) :
    let m := ramificationIndex b i
    ∃ (δ : ℝ) (_hδ : 0 < δ) (hδ₁ : δ ≤ 1) (η : ℂ),
      η ^ m = σ ∧
      ∀ t (ht : t ∈ Ioo (0 : ℝ) δ),
        ∃ s : ball (0 : ℂ) r,
          s.val = ((t ^ ((m : ℝ)⁻¹) : ℝ) : ℂ) * η ∧
          a (ULift.up ⟨t, ⟨ht.1.le,ht.2.le.trans hδ₁⟩⟩) = u s := by
  let m := ramificationIndex b i
  have hm : m ≠ 0 := by have := ramificationIndex_ge_two b i; omega
  let ρ (t : ℝ) := t ^ ((m : ℝ)⁻¹)
  have hρ : Continuous ρ := Real.continuous_rpow_const (inv_nonneg.mpr (Nat.cast_nonneg m))
  have hpos (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < ρ t :=
    Real.rpow_pos_of_pos ht.1 _
  have hPow (t : unitInterval) : (ρ t.val : ℂ)^m = (t.val : ℂ) := by
    have hn : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    rw [← Complex.ofReal_pow]
    apply congrArg Complex.ofReal
    change (t.val ^ ((m : ℝ)⁻¹)) ^ m = t.val
    rw [← Real.rpow_natCast, ← Real.rpow_mul t.property.1, inv_mul_cancel₀ hn, Real.rpow_one]
  refine compactPeriodInterval_follows_branch_ray b p hp i hr u hOpen hProj a ha₀ ρ hρ hpos σ ?_
  intro t
  rw [show (ρ t.down.val : ℂ) ^ ramificationIndex b i = (t.down.val : ℂ) from hPow t.down]
  exact ha t

/-- A branch coordinate can be centered at the specified point of a
ramified fibre, also when that fibre contains more than one point. -/
theorem exists_compactPeriod_openBranchDisk_at_point
    (i : IncidenceIndex) (x : schemeComplexPoints (compactPeriodOver b p hp))
    (hx : schemeComplexPoints.map (compactPeriodProjectionOver b p hp) x =
      finiteParameterPoint (p i)) :
    ∃ (r : ℝ) (hr : 0 < r)
      (u : C(ball (0 : ℂ) r, schemeComplexPoints (compactPeriodOver b p hp))),
      IsOpenEmbedding u ∧ u ⟨0,mem_ball_self hr⟩ = x ∧
      (∀ s : ball (0 : ℂ) r, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (u s) =
        finiteParameterPoint (branchParameter b p i s.val)) ∧
      (∀ (a : ℂ) (ha : a ^ ramificationIndex b i = 1) (hNorm : ‖a‖ = 1) (s : ball (0 : ℂ) r),
        schemeComplexPoints.map
          (compactPeriodDeckOver b p hp a (branchRotation_coverDegree_eq_one b i ha)).hom (u s) =
          u (finiteBranchDiskRotate a hNorm s)) ∧
      ∀ (s : ball (0 : ℂ) r), s.val ≠ 0 → ∃ z : unbranchedCover b p,
        u s = compactPeriodPathInclusion b p hp z := by
  obtain ⟨r,hr,u,hOpen,hProj,hEquiv,hUnbranched⟩ :=
    exists_compactPeriod_openBranchDisk_with_unbranched b p hp i
  let m := ramificationIndex b i
  have hm : m ≠ 0 := by have := ramificationIndex_ge_two b i; omega
  let δ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hδr : δ < r := half_lt_self hr
  have hX : schemeComplexPoints.map (compactPeriodProjectionOver b p hp) x ∈
      finiteParameterPoint '' ball (p i) (δ ^ m) :=
    ⟨p i,mem_ball_self (pow_pos hδ _),hx.symm⟩
  obtain ⟨a,ha,s,_,hs⟩ := finiteBranchDiskTranslateCovers b p hp i hδ hδr u hProj hUnbranched x hX
  let D := schemeComplexPointsFunctor.map (compactPeriodDeckOver b p hp a ha).hom
  let e := TopCat.homeoOfIso (schemeComplexPointsFunctor.mapIso (compactPeriodDeckOver b p hp a ha))
  let U : C(ball (0 : ℂ) r, schemeComplexPoints (compactPeriodOver b p hp)) :=
    ⟨e ∘ u, e.continuous.comp u.continuous⟩
  have hπ := (deckPoint_over b p hp a ha (u s)).symm.trans
    ((congrArg (schemeComplexPoints.map (compactPeriodProjectionOver b p hp)) hs).trans hx)
  have hs₀ : s.val = 0 := by
    have he := finiteParameterPoint_injective ((hProj s).symm.trans hπ)
    change p i + s.val ^ m = p i at he
    exact eq_zero_of_pow_eq_zero (add_left_cancel (he.trans (add_zero _).symm))
  have he₀ : U ⟨0,mem_ball_self hr⟩ = x := by
    exact (congrArg U (Subtype.ext hs₀.symm)).trans hs
  refine ⟨r,hr,U,e.isOpenEmbedding.comp hOpen,he₀,?_,?_,?_⟩
  · intro t
    exact (deckPoint_over b p hp a ha (u t)).trans (hProj t)
  · intro c hc hNorm t
    change schemeComplexPoints.map
      (compactPeriodDeckOver b p hp c (branchRotation_coverDegree_eq_one b i hc)).hom
        (schemeComplexPoints.map (compactPeriodDeckOver b p hp a ha).hom (u t)) =
      schemeComplexPoints.map (compactPeriodDeckOver b p hp a ha).hom (u (finiteBranchDiskRotate c hNorm t))
    rw [deckPoints_commute, hEquiv c hc hNorm t]
  · intro t ht
    obtain ⟨z,hz⟩ := hUnbranched t ht
    refine ⟨rotateCoverPoint b p a ha z, ?_⟩
    change D (u t) = _
    rw [hz]
    exact deckPoint_pathInclusion b p hp a ha z

/-- The actual lift of either real half-interval has one fixed angular
index in the branch disk, whose parity records the side of the base interval. -/
theorem compactPeriodStraightInterval_ordered_branch_ray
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
    ∃ (δ : ℝ) (_hδ : 0 < δ) (hδ₁ : δ ≤ 1) (R : ℝ) (_hR : 0 < R)
      (k : ℕ), k < 2*m ∧ (-1 : ℂ)^k = (if 0 < σ then 1 else -1) ∧
      ∀ t (ht : t ∈ Ioo (0 : ℝ) δ),
        ∃ s : ball (0 : ℂ) r,
          s.val = intervalBranchRay m k (t ^ ((m : ℝ)⁻¹) * R) ∧
          a (ULift.up ⟨t, ⟨ht.1.le,ht.2.le.trans hδ₁⟩⟩) = u s := by
  let m := ramificationIndex b i
  have hm : m ≠ 0 := by have := ramificationIndex_ge_two b i; omega
  obtain ⟨δ,hδ,hδ₁,η,hη,hRay⟩ :=
    compactPeriodStraightInterval_follows_branch_ray b p hp i hr u hOpen hProj a ha₀ (σ : ℂ) ha
  have hηne : η ≠ 0 := by
    intro h
    rw [h, zero_pow hm] at hη
    exact hσ (Complex.ofReal_injective hη.symm)
  let R := ‖η‖
  have hR : 0 < R := norm_pos_iff.mpr hηne
  have hRpow : R^m = |σ| := by
    rw [← norm_pow, hη, Complex.norm_real, Real.norm_eq_abs]
  let sign : ℂ := if 0 < σ then 1 else -1
  have hSign : sign = 1 ∨ sign = -1 := by
    unfold sign
    split_ifs <;> simp
  have hηPow : η^m = (R : ℂ)^m * sign := by
    rw [← Complex.ofReal_pow, hRpow, hη]
    by_cases h : 0 < σ
    · simp [sign,h,abs_of_pos h]
    · have hNeg : σ < 0 := lt_of_le_of_ne (not_lt.mp h) hσ
      simp [sign,h,abs_of_neg hNeg]
  obtain ⟨k,hk,hkRay,hkSign⟩ := intervalBranchRay_of_signed_power hm hR hSign hηPow
  refine ⟨δ,hδ,hδ₁,R,hR,k,hk,hkSign,?_⟩
  intro t ht
  obtain ⟨s,hs,hsa⟩ := hRay t ht
  refine ⟨s,?_,hsa⟩
  rw [hs,hkRay,intervalBranchRay,intervalBranchRay,Complex.ofReal_mul,mul_assoc]

/-- A neighborhood of an unbranched point on a straight lifted interval
can isolate that edge from all other deck translates and from any
specified closed part of its own parameter interval. -/
theorem exists_open_isolating_straightLift
    (a : TopCat.I ⟶ schemePointSpace (compactPeriodOver b p hp))
    (t₀ σ : ℂ) (hσ : σ ≠ 0)
    (ha : ∀ t : TopCat.I,
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a t) =
        finiteParameterPoint (t₀ + (t.down.val : ℂ) * σ))
    (t : TopCat.I) (x : unbranchedCover b p)
    (ht : a t = compactPeriodPathInclusion b p hp x)
    (V : Set TopCat.I) (hV : IsOpen V) (htV : t ∈ V) :
    ∃ W : TopologicalSpace.Opens (schemeComplexPoints (compactPeriodOver b p hp)),
      a t ∈ W ∧ (∀ s : TopCat.I, a s ∈ W → s ∈ V) ∧
      ∀ (z : ℂ) (hz : z ^ b.coverDegree = 1), z ≠ 1 →
        ∀ s : TopCat.I, schemeComplexPoints.map
          (compactPeriodDeckOver b p hp z hz).hom (a s) ∉ W := by
  let Y := schemeComplexPoints (compactPeriodOver b p hp)
  let : T2Space Y := compactPeriodPoints_t2Space b p hp
  let : T2Space ↥(schemeComplexPointsFunctor.obj (compactPeriodOver b p hp)) :=
    compactPeriodPoints_t2Space b p hp
  let : T2Space ↥(schemePointSpace (compactPeriodOver b p hp)) :=
    compactPeriodPoints_t2Space b p hp
  have : CompactSpace TopCat.I := inferInstanceAs (CompactSpace (ULift unitInterval))
  let G := {z : ℂ // z ^ b.coverDegree = 1}
  let : Finite G := finite_coverRoots b.coverDegree b.coverDegree_ne_zero
  let G' := {z : G // z.val ≠ 1}
  let d (z : G') := schemeComplexPointsFunctor.map
    (compactPeriodDeckOver b p hp z.val.val z.val.property).hom
  let S := ⋃ z : G', Set.range (fun s : TopCat.I => d z (a s))
  have hS : IsClosed S := by
    apply isClosed_iUnion_of_finite
    intro z
    have hzC : Continuous (d z) := (d z).hom.continuous
    exact (isCompact_range (hzC.comp a.hom.continuous)).isClosed
  have hτ {s t : TopCat.I} (he : t₀ + (s.down.val : ℂ)*σ = t₀ + (t.down.val : ℂ)*σ) :
      s = t := by
    apply ULift.ext
    exact Subtype.ext (Complex.ofReal_injective (mul_right_cancel₀ hσ (add_left_cancel he)))
  have hS₀ : a t ∉ S := by
    intro h
    obtain ⟨z,s,he⟩ := Set.mem_iUnion.mp h
    have hπ := congrArg (schemeComplexPoints.map (compactPeriodProjectionOver b p hp)) he
    change schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
      (schemeComplexPoints.map (compactPeriodDeckOver b p hp z.val.val z.val.property).hom (a s)) =
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a t) at hπ
    rw [deckPoint_over, ha s, ha t] at hπ
    have hst := hτ (finiteParameterPoint_injective hπ)
    subst s
    change schemeComplexPoints.map (compactPeriodDeckOver b p hp z.val.val z.val.property).hom (a t) =
      a t at he
    rw [ht, deckPoint_pathInclusion] at he
    have hx := (compactPeriodPathInclusion_isOpenEmbedding b p hp).injective he
    have hy : x.val.2 ≠ 0 := by
      intro h
      have he := x.property.2
      rw [h,zero_pow b.coverDegree_ne_zero] at he
      exact unbranched_coverEvaluation_ne_zero b p _ x.property.1 he.symm
    have hyy : z.val.val * x.val.2 = 1 * x.val.2 :=
      (congrArg (fun y : unbranchedCover b p => y.val.2) hx).trans (one_mul _).symm
    exact z.property (mul_right_cancel₀ hy hyy)
  have hV' : IsClosed (a '' Vᶜ) := (hV.isClosed_compl.isCompact.image a.hom.continuous).isClosed
  have hV₀ : a t ∉ a '' Vᶜ := by
    rintro ⟨s,hs,he⟩
    have hπ := congrArg (schemeComplexPoints.map (compactPeriodProjectionOver b p hp)) he
    rw [ha s,ha t] at hπ
    exact hs (hτ (finiteParameterPoint_injective hπ) ▸ htV)
  let W : TopologicalSpace.Opens Y := ⟨(S ∪ a '' Vᶜ)ᶜ,(hS.union hV').isOpen_compl⟩
  refine ⟨W,fun h => h.elim hS₀ hV₀,?_,?_⟩
  · intro s hs
    by_contra h
    exact hs (Or.inr ⟨s,h,rfl⟩)
  · intro z hz hz₁ s hs
    exact hs (Or.inl (Set.mem_iUnion.mpr ⟨⟨⟨z,hz⟩,hz₁⟩,⟨s,rfl⟩⟩))

#print axioms compactPeriodInterval_follows_branch_ray
#print axioms compactPeriodStraightInterval_follows_branch_ray
#print axioms exists_compactPeriod_openBranchDisk_at_point
#print axioms compactPeriodStraightInterval_ordered_branch_ray
#print axioms exists_open_isolating_straightLift

end

end MumfordUpstream.CyclicPeriodCompactCurve
