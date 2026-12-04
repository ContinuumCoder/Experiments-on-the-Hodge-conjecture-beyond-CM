import MumfordUpstream.CyclicEisensteinBranchFibre

/-! The local rotation chart has open image in the actual compact
normalization. At the Eisenstein double branch this uses the exact
stabilizer, which distinguishes the two discs over the base. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Metric Set Topology Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

theorem compactPeriod_branchPoint_fixed_iff (i : IncidenceIndex)
    (x : schemeComplexPoints (compactPeriodOver b p hp))
    (hx : schemeComplexPoints.map (compactPeriodProjectionOver b p hp) x = finiteParameterPoint (p i))
    (a : ℂ) (ha : a ^ b.coverDegree = 1) :
    compactPeriodDeckPointMap b p hp a ha x = x ↔ a ^ ramificationIndex b i = 1 := by
  refine ⟨?_, fun h => compactPeriod_branchPoint_fixed b p hp i x hx a h⟩
  cases b <;> cases i
  · intro _
    simpa [ramificationIndex, branchExponent, CoverType.coverDegree, CoverType.firstExponent] using ha
  · intro _
    simpa [ramificationIndex, branchExponent, CoverType.coverDegree] using ha
  · intro he
    have hc := (compactEisenstein_doubleBranch_fixed_iff p hp _ x hx a ha).mp he
    simpa [ramificationIndex, branchExponent, CoverType.coverDegree, CoverType.firstExponent] using hc
  · intro _
    simpa [ramificationIndex, branchExponent, CoverType.coverDegree] using ha

private theorem unbranchedDeck_free (x : unbranchedCover b p) (a z : ℂ)
    (ha : a ^ b.coverDegree = 1) (hz : z ^ b.coverDegree = 1)
    (h : rotateCoverPoint b p a ha x = rotateCoverPoint b p z hz x) : a = z := by
  have hx : x.val.2 ≠ 0 := by
    intro e
    have he := x.property.2
    rw [e, zero_pow b.coverDegree_ne_zero] at he
    exact unbranched_coverEvaluation_ne_zero b p _ x.property.1 he.symm
  have he : a * x.val.2 = z * x.val.2 := congrArg (fun y : unbranchedCover b p => y.val.2) h
  exact mul_right_cancel₀ hx he

private abbrev Disk (r : ℝ) := ↥(ball (0 : ℂ) r)
private abbrev X := schemeComplexPoints (compactPeriodOver b p hp)

theorem exists_compactPeriod_openBranchDisk_with_unbranched (i : IncidenceIndex) :
    ∃ (r : ℝ) (_hr : 0 < r) (u : C(Disk r, X b p hp)),
      IsOpenEmbedding u ∧
      (∀ s : Disk r, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (u s) =
        finiteParameterPoint (branchParameter b p i s.val)) ∧
      (∀ (a : ℂ) (ha : a ^ ramificationIndex b i = 1) (hNorm : ‖a‖ = 1) (s : Disk r),
        schemeComplexPoints.map
          (compactPeriodDeckOver b p hp a (branchRotation_coverDegree_eq_one b i ha)).hom (u s) =
          u (finiteBranchDiskRotate a hNorm s)) ∧
      ∀ (s : Disk r), s.val ≠ 0 → ∃ z : unbranchedCover b p,
        u s = compactPeriodPathInclusion b p hp z := by
  classical
  obtain ⟨r,hr,u,hu,hU,hEquiv,hUnbranched⟩ := exists_equivariant_finiteBranchDisk b p hp i
  let : T2Space (X b p hp) := compactPeriodPoints_t2Space b p hp
  let m := ramificationIndex b i
  have hm : m ≠ 0 := by have := ramificationIndex_ge_two b i; omega
  let δ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hδr : δ < r := half_lt_self hr
  let B := closedBall (0 : ℂ) δ
  let v (s : B) : Disk r := ⟨s.val, mem_ball.mpr ((mem_closedBall.mp s.property).trans_lt hδr)⟩
  have hvC : Continuous v := continuous_subtype_val.subtype_mk _
  let f (s : Disk δ) : Disk r := ⟨s.val, mem_ball.mpr ((mem_ball.mp s.property).trans hδr)⟩
  let U : C(Disk δ, X b p hp) := ⟨u ∘ f, u.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  let q := schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
  let W := q ⁻¹' (finiteParameterPoint '' ball (p i) (δ^m))
  have hW : IsOpen W := (finiteParameterPoint_isOpenEmbedding.isOpenMap _ isOpen_ball).preimage
    (schemeComplexPoints.continuous_map (compactPeriodProjectionOver b p hp))
  let G := {a : ℂ // a ^ b.coverDegree = 1}
  let : Finite G := finite_coverRoots b.coverDegree b.coverDegree_ne_zero
  let Bad := {g : G // g.val^m ≠ 1}
  let a (g : Bad) : ℂ := g.val.val
  have hA (g : Bad) : (a g)^b.coverDegree = 1 := g.val.property
  let D (g : Bad) := schemeComplexPoints.map (compactPeriodDeckOver b p hp (a g) (hA g)).hom
  let Z : Set (X b p hp) := ⋃ g : Bad, range (fun s : B => D g (u (v s)))
  have hZ : IsClosed Z := by
    let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    apply isClosed_iUnion_of_finite
    intro g
    have hD : Continuous (D g) := schemeComplexPoints.continuous_map _
    exact (isCompact_range (hD.comp (u.continuous.comp hvC))).isClosed
  have hTile : range U = W \ Z := by
    ext x
    constructor
    · rintro ⟨s,rfl⟩
      have hWs : U s ∈ W := by
        refine ⟨branchParameter b p i (f s).val, ?_, (hU (f s)).symm⟩
        rw [mem_ball, dist_eq_norm]
        have ht : branchParameter b p i (f s).val - p i = s.val^m := by
          change p i + s.val^m - p i = _
          ring
        rw [ht, Complex.norm_pow]
        exact pow_lt_pow_left₀ (mem_ball_zero_iff.mp s.property) (norm_nonneg _) hm
      refine ⟨hWs,fun h => ?_⟩
      obtain ⟨g,t,he⟩ := mem_iUnion.mp h
      change schemeComplexPoints.map (compactPeriodDeckOver b p hp (a g) (hA g)).hom (u (v t)) =
        u (f s) at he
      have hQ := congrArg q he
      change schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
        (schemeComplexPoints.map (compactPeriodDeckOver b p hp (a g) (hA g)).hom (u (v t))) =
        schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (u (f s)) at hQ
      rw [deckPoint_over, hU, hU] at hQ
      have he' := finiteParameterPoint_injective hQ
      have hP : (v t).val^m = (f s).val^m := add_left_cancel he'
      by_cases ht : (v t).val = 0
      · have hs : (f s).val = 0 := by
          rw [ht, zero_pow hm] at hP
          exact eq_zero_of_pow_eq_zero hP.symm
        have heST : v t = f s := Subtype.ext (ht.trans hs.symm)
        rw [heST] at he
        have hB := hU (f s)
        rw [hs,branchParameter_at_zero] at hB
        exact g.property ((compactPeriod_branchPoint_fixed_iff b p hp i (u (f s)) hB
          (a g) (hA g)).mp he)
      · let c := (f s).val / (v t).val
        have hc : c^m = 1 := by
          dsimp only [c]
          rw [div_pow, ← hP, div_self (pow_ne_zero _ ht)]
        have hnorm := Complex.norm_eq_one_of_pow_eq_one hc hm
        have heRot : finiteBranchDiskRotate c hnorm (v t) = f s :=
          Subtype.ext (div_mul_cancel₀ _ ht)
        have heC := hEquiv c hc hnorm (v t)
        rw [heRot] at heC
        obtain ⟨y,hy⟩ := hUnbranched (v t) ht
        rw [hy, deckPoint_pathInclusion] at he heC
        have hy' := (compactPeriodPathInclusion_isOpenEmbedding b p hp).injective (he.trans heC.symm)
        have hEq := unbranchedDeck_free b p y (a g) c (hA g)
          (branchRotation_coverDegree_eq_one b i hc) hy'
        apply g.property
        change (a g)^m = 1
        rw [hEq]
        exact hc
    · rintro ⟨hx,hz⟩
      obtain ⟨c,hc,s,hs,he⟩ := finiteBranchDiskTranslateCovers b p hp i hδ hδr u hU hUnbranched x hx
      have hcm : c^m = 1 := by
        by_contra hh
        let g : Bad := ⟨⟨c,hc⟩,hh⟩
        let t : B := ⟨s.val, mem_closedBall_zero_iff.mpr hs.le⟩
        exact hz (mem_iUnion.mpr ⟨g,t,he⟩)
      have hnorm := Complex.norm_eq_one_of_pow_eq_one hcm hm
      let t : Disk δ := ⟨c*s.val, by rwa [mem_ball_zero_iff,norm_mul,hnorm,one_mul]⟩
      have heRot : finiteBranchDiskRotate c hnorm s = f t := rfl
      exact ⟨t, (congrArg u heRot).symm.trans ((hEquiv c hcm hnorm s).symm.trans he)⟩
  have hEmb : IsEmbedding (fun s : B => u (v s)) := by
    let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact ((u.continuous.comp hvC).isClosedEmbedding
      (hu.comp (fun _ _ h => Subtype.ext (congrArg (fun s : Disk r => s.val) h)))).isEmbedding
  let j (s : Disk δ) : B := ⟨s.val, mem_closedBall.mpr (mem_ball.mp s.property).le⟩
  have hj : IsEmbedding j := IsEmbedding.of_comp
    (continuous_subtype_val.subtype_mk _)
    (show Continuous (Subtype.val : B → ℂ) from continuous_subtype_val) IsEmbedding.subtypeVal
  refine ⟨δ,hδ,U,⟨hEmb.comp hj,hTile.symm ▸ hW.sdiff hZ⟩,fun s => hU (f s),?_,?_⟩
  · intro z hz hzN s
    exact hEquiv z hz hzN (f s)
  · intro s hs
    exact hUnbranched (f s) hs

theorem exists_compactPeriod_openBranchDisk (i : IncidenceIndex) :
    ∃ (r : ℝ) (_hr : 0 < r) (u : C(Disk r, X b p hp)),
      IsOpenEmbedding u ∧
      (∀ s : Disk r, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (u s) =
        finiteParameterPoint (branchParameter b p i s.val)) ∧
      ∀ (a : ℂ) (ha : a ^ ramificationIndex b i = 1) (hNorm : ‖a‖ = 1) (s : Disk r),
        schemeComplexPoints.map
          (compactPeriodDeckOver b p hp a (branchRotation_coverDegree_eq_one b i ha)).hom (u s) =
          u (finiteBranchDiskRotate a hNorm s) := by
  obtain ⟨r,hr,u,hu,hProj,hEquiv,_⟩ := exists_compactPeriod_openBranchDisk_with_unbranched b p hp i
  exact ⟨r,hr,u,hu,hProj,hEquiv⟩

#print axioms compactPeriod_branchPoint_fixed_iff
#print axioms exists_compactPeriod_openBranchDisk
#print axioms exists_compactPeriod_openBranchDisk_with_unbranched

end

end MumfordUpstream.CyclicPeriodCompactCurve
