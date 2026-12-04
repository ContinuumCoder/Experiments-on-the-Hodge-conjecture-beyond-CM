import MumfordUpstream.CyclicPeriodDeckBranchDisk
import MumfordUpstream.CyclicPeriodHomologyCharacter
import MumfordUpstream.CyclicPeriodCompactMarkingExtension

/-! The finite ramification fibres are deck orbits. The local rotation
subgroup fixes every point of the fibre, including the endpoints of lifted
interval paths. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Metric Polynomial Set Topology
open Mumford.Cubic Mumford.CyclicPeriodField OAI.PiExponent
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem finiteParameterPoint_isOpenEmbedding : IsOpenEmbedding finiteParameterPoint := by
  let e : ℂ ≃ affineComplexPoints ℂ[X] :=
    ⟨Polynomial.aeval, fun (x : affineComplexPoints ℂ[X]) => x Polynomial.X,
      Polynomial.aeval_X, fun x => Polynomial.algHom_ext (Polynomial.aeval_X (x Polynomial.X))⟩
  let E : ℂ ≃ₜ affineComplexPoints ℂ[X] := {
    toEquiv := e
    continuous_toFun := by
      apply (affineComplexPoints.continuous_iff _).mpr
      intro f
      change Continuous (fun z : ℂ => Polynomial.aeval z f)
      have he (z : ℂ) : Polynomial.aeval z f = f.eval z := by
        rw [Polynomial.aeval_def]
        exact Polynomial.eval₂_id
      simpa only [he] using f.continuous
    continuous_invFun := (affineComplexPoints.continuous_iff _).mp continuous_id Polynomial.X }
  let : IsOpenImmersion finiteParameterChartOver.left := ProjectiveLine.chartMap_isOpenImmersion ℂ false
  exact (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion finiteParameterChartOver).comp
    ((affineSchemePointHomeomorph ℂ[X]).isOpenEmbedding.comp E.isOpenEmbedding)

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

/-- The scalar deck action is transitive on each unbranched fibre of
the actual affine covering. -/
theorem unbranchedPeriodRotate_transitive {x y : unbranchedCover b p}
    (ht : x.val.1 = y.val.1) :
    ∃ (a : ℂ) (ha : a ^ b.coverDegree = 1), rotateCoverPoint b p a ha x = y := by
  have hx : x.val.2 ≠ 0 := by
    intro h
    have he := x.property.2
    rw [h, zero_pow b.coverDegree_ne_zero] at he
    exact unbranched_coverEvaluation_ne_zero b p _ x.property.1 he.symm
  let a := y.val.2 / x.val.2
  have ha : a ^ b.coverDegree = 1 := by
    dsimp [a]
    rw [div_pow, y.property.2, x.property.2, ht,
      div_self (unbranched_coverEvaluation_ne_zero b p _ y.property.1)]
  refine ⟨a, ha, Subtype.ext (Prod.ext ht ?_)⟩
  exact div_mul_cancel₀ _ hx

theorem deckPoint_over (z : ℂ) (hz : z ^ b.coverDegree = 1)
    (x : schemeComplexPoints (compactPeriodOver b p hp)) :
    schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
        (schemeComplexPoints.map (compactPeriodDeckOver b p hp z hz).hom x) =
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) x := by
  change schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
    (schemeComplexPoints.map (compactPeriodDeckOver b p hp z hz).hom x) = _
  rw [← schemeComplexPoints.map_comp]
  congr 1
  apply Over.OverMorphism.ext
  exact compactPeriodDeck_over b p hp z hz

theorem deckPoints_commute (a z : ℂ)
    (ha : a ^ b.coverDegree = 1) (hz : z ^ b.coverDegree = 1)
    (x : schemeComplexPoints (compactPeriodOver b p hp)) :
    schemeComplexPoints.map (compactPeriodDeckOver b p hp a ha).hom
    (schemeComplexPoints.map (compactPeriodDeckOver b p hp z hz).hom x) =
    schemeComplexPoints.map (compactPeriodDeckOver b p hp z hz).hom
      (schemeComplexPoints.map (compactPeriodDeckOver b p hp a ha).hom x) := by
  rw [← schemeComplexPoints.map_comp, ← schemeComplexPoints.map_comp]
  congr 1
  apply Over.OverMorphism.ext
  calc
    _ = (compactPeriodDeck b p hp (z*a) (by rw [mul_pow,hz,ha,one_mul])).hom :=
      congrArg Iso.hom (compactPeriodDeck_trans b p hp z a hz ha)
    _ = (compactPeriodDeck b p hp (a*z) (by rw [mul_pow,ha,hz,one_mul])).hom := by
      have he {v w : ℂ} (hv : v ^ b.coverDegree = 1) (hw : w ^ b.coverDegree = 1)
          (h : v = w) : (compactPeriodDeck b p hp v hv).hom = (compactPeriodDeck b p hp w hw).hom := by
        subst w
        rfl
      exact he _ _ (mul_comm z a)
    _ = _ := (congrArg Iso.hom (compactPeriodDeck_trans b p hp a z ha hz)).symm

theorem deckPoint_pathInclusion (z : ℂ) (hz : z ^ b.coverDegree = 1)
    (y : unbranchedCover b p) :
    schemeComplexPoints.map (compactPeriodDeckOver b p hp z hz).hom (compactPeriodPathInclusion b p hp y) =
      compactPeriodPathInclusion b p hp (rotateCoverPoint b p z hz y) := by
  have h := ConcreteCategory.congr_hom (unbranchedPeriodInclusion_deck b p hp z hz) y
  exact h

theorem finite_coverRoots (n : ℕ) (hn : n ≠ 0) : Finite {z : ℂ // z ^ n = 1} := by
  let : NeZero n := ⟨hn⟩
  let e (z : {w : ℂ // w ^ n = 1}) : rootsOfUnity n ℂ :=
    ⟨Units.mk0 z.val (fun h => by
      have he := z.property
      rw [h, zero_pow hn] at he
      exact zero_ne_one he), (mem_rootsOfUnity' _ _).mpr z.property⟩
  exact Finite.of_injective e (fun x y h =>
    Subtype.ext (congrArg (fun z : rootsOfUnity n ℂ => ((z : ℂˣ) : ℂ)) h))

theorem finiteBranchDiskTranslateCovers (i : IncidenceIndex)
    {r δ : ℝ} (hδ : 0 < δ) (hδr : δ < r)
    (u : C((ball (0 : ℂ) r : Set ℂ), schemeComplexPoints (compactPeriodOver b p hp)))
    (hU : ∀ s : ball (0 : ℂ) r,
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (u s) =
        finiteParameterPoint (branchParameter b p i s.val))
    (hUnbranched : ∀ (s : ball (0 : ℂ) r), s.val ≠ 0 →
      ∃ z : unbranchedCover b p, u s = compactPeriodPathInclusion b p hp z)
    (x : schemeComplexPoints (compactPeriodOver b p hp))
    (hx : schemeComplexPoints.map (compactPeriodProjectionOver b p hp) x ∈
      finiteParameterPoint '' ball (p i) (δ ^ ramificationIndex b i)) :
    ∃ (z : ℂ) (hz : z ^ b.coverDegree = 1)
      (s : ball (0 : ℂ) r), ‖s.val‖ < δ ∧
      schemeComplexPoints.map (compactPeriodDeckOver b p hp z hz).hom (u s) = x := by
  classical
  let X := schemeComplexPoints (compactPeriodOver b p hp)
  let : T2Space X := compactPeriodPoints_t2Space b p hp
  let q := schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
  let j := compactPeriodPathInclusion b p hp
  let m := ramificationIndex b i
  have hm : m ≠ 0 := by have := ramificationIndex_ge_two b i; omega
  let B := closedBall (0 : ℂ) δ
  let w (s : B) : ball (0 : ℂ) r := ⟨s.val, mem_ball.mpr ((mem_closedBall.mp s.property).trans_lt hδr)⟩
  have hw : Continuous w := continuous_subtype_val.subtype_mk _
  let G := {z : ℂ // z ^ b.coverDegree = 1}
  let g (z : G) : ℂ := z.val
  have hg (z : G) : (g z)^b.coverDegree = 1 := z.property
  let : Finite G := finite_coverRoots _ b.coverDegree_ne_zero
  let D (z : G) := schemeComplexPoints.map (compactPeriodDeckOver b p hp (g z) (hg z)).hom
  let S : Set X := ⋃ z : G, range (fun s : B => D z (u (w s)))
  have hS : IsClosed S := by
    let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    apply isClosed_iUnion_of_finite
    intro z
    have hD : Continuous (D z) := schemeComplexPoints.continuous_map _
    exact (isCompact_range (hD.comp (u.continuous.comp hw))).isClosed
  let V : Set X := q ⁻¹' (finiteParameterPoint '' ball (p i) (δ^m))
  have hV : IsOpen V := ((finiteParameterPoint_isOpenEmbedding.isOpenMap) _
    isOpen_ball).preimage (schemeComplexPoints.continuous_map _)
  have hxV : x ∈ V := hx
  have hj (y : unbranchedCover b p) (hy : j y ∈ V) : j y ∈ S := by
    obtain ⟨t,ht,he⟩ := hy
    change finiteParameterPoint t = schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
      (compactPeriodPathInclusion b p hp y) at he
    rw [compactPeriodProjection_pathInclusion b p hp y] at he
    have ht' : t = y.val.1 := finiteParameterPoint_injective he
    obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (t - p i) (Nat.pos_of_ne_zero hm)
    have hsB : ‖s‖ < δ := by
      have hN : ‖s‖ ^ m < δ ^ m := by
        rw [← Complex.norm_pow, hs]
        simpa only [dist_eq_norm] using mem_ball.mp ht
      exact lt_of_not_ge (fun hh => not_lt_of_ge (pow_le_pow_left₀ hδ.le hh _) hN)
    have hs0 : s ≠ 0 := by
      intro h
      rw [h, zero_pow hm] at hs
      exact y.property.1 ⟨i,(sub_eq_zero.mp hs.symm).symm.trans ht'⟩
    let v : B := ⟨s, mem_closedBall_zero_iff.mpr hsB.le⟩
    obtain ⟨y₀,hy₀⟩ := hUnbranched (w v) hs0
    have hPar : branchParameter b p i (w v).val = t := by
      change p i + s^m = t
      rw [hs, add_sub_cancel]
    have hQ := (hU (w v)).symm.trans (congrArg
      (schemeComplexPoints.map (compactPeriodProjectionOver b p hp)) hy₀)
    rw [hPar, compactPeriodProjection_pathInclusion b p hp y₀] at hQ
    have hCoord : y₀.val.1 = y.val.1 := (finiteParameterPoint_injective hQ).symm.trans ht'
    obtain ⟨z,hz,hyz⟩ := unbranchedPeriodRotate_transitive b p (x := y₀) (y := y) hCoord
    refine mem_iUnion.mpr ⟨⟨z,hz⟩, v, ?_⟩
    change schemeComplexPoints.map (compactPeriodDeckOver b p hp z hz).hom (u (w v)) = j y
    rw [hy₀]
    change schemeComplexPoints.map (compactPeriodDeckOver b p hp z hz).hom
      (compactPeriodPathInclusion b p hp y₀) = compactPeriodPathInclusion b p hp y
    rw [deckPoint_pathInclusion, hyz]
  have hcl : x ∈ closure (range j ∩ V) := by
    rw [mem_closure_iff_nhdsWithin_neBot]
    have hD := compactPeriodPathInclusion_denseRange b p hp
    rw [inter_comm, nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (hV.mem_nhds hxV))]
    exact mem_closure_iff_nhdsWithin_neBot.mp (hD x)
  have hxS : x ∈ S := by
    apply closure_minimal _ hS hcl
    rintro _ ⟨⟨y,rfl⟩,hy⟩
    exact hj y hy
  obtain ⟨z,v,hv⟩ := mem_iUnion.mp hxS
  have hF := congrArg q hv
  change schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
    (schemeComplexPoints.map (compactPeriodDeckOver b p hp (g z) (hg z)).hom (u (w v))) =
    schemeComplexPoints.map (compactPeriodProjectionOver b p hp) x at hF
  rw [deckPoint_over, hU] at hF
  obtain ⟨t, ht, he⟩ := hx
  have hT := finiteParameterPoint_injective (hF.trans he.symm)
  have hPs : (w v).val ^ m = t - p i := by
    change p i + (w v).val ^ m = t at hT
    linear_combination hT
  have hLt : ‖(w v).val‖ ^ m < δ ^ m := by
    rw [← Complex.norm_pow, hPs]
    simpa only [dist_eq_norm] using mem_ball.mp ht
  refine ⟨g z,hg z,w v,?_,hv⟩
  exact lt_of_not_ge (fun hh => not_lt_of_ge (pow_le_pow_left₀ hδ.le hh _) hLt)

/-- Every point of a finite ramification fibre is fixed by the rotations
of the local branch disk. The statement refers to the native algebraic
scheme automorphisms, as needed when a lifted chain ends on the fibre. -/
theorem compactPeriod_branchPoint_fixed (i : IncidenceIndex)
    (x : schemeComplexPoints (compactPeriodOver b p hp))
    (hx : schemeComplexPoints.map (compactPeriodProjectionOver b p hp) x = finiteParameterPoint (p i))
    (a : ℂ) (ha : a ^ ramificationIndex b i = 1) :
    compactPeriodDeckPointMap b p hp a (branchRotation_coverDegree_eq_one b i ha) x = x := by
  obtain ⟨r,hr,u,_,hU,hEquiv,hUnbranched⟩ := exists_equivariant_finiteBranchDisk b p hp i
  let m := ramificationIndex b i
  have hm : m ≠ 0 := by have := ramificationIndex_ge_two b i; omega
  obtain ⟨z,hz,s,_,hv⟩ := finiteBranchDiskTranslateCovers b p hp i (half_pos hr) (half_lt_self hr)
    u hU hUnbranched x ⟨p i, mem_ball_self (pow_pos (half_pos hr) _), hx.symm⟩
  let q := schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
  let D := schemeComplexPoints.map (compactPeriodDeckOver b p hp z hz).hom
  have hF := congrArg q hv
  change schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (D (u s)) =
    schemeComplexPoints.map (compactPeriodProjectionOver b p hp) x at hF
  change schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
    (schemeComplexPoints.map (compactPeriodDeckOver b p hp z hz).hom (u s)) = _ at hF
  rw [deckPoint_over, hU, hx] at hF
  have hs0 : s.val = 0 := by
    have h := finiteParameterPoint_injective hF
    change p i + s.val ^ m = p i at h
    exact eq_zero_of_pow_eq_zero (add_left_cancel (h.trans (add_zero _).symm))
  change schemeComplexPoints.map (compactPeriodDeckOver b p hp a _).hom x = x
  rw [← hv]
  change schemeComplexPoints.map (compactPeriodDeckOver b p hp a _).hom
    (schemeComplexPoints.map (compactPeriodDeckOver b p hp z hz).hom (u s)) = _
  rw [deckPoints_commute]
  change D (schemeComplexPoints.map _ (u s)) = D (u s)
  have hNorm := Complex.norm_eq_one_of_pow_eq_one ha hm
  rw [hEquiv a ha hNorm]
  congr 2
  apply Subtype.ext
  change a * s.val = s.val
  rw [hs0, mul_zero]

#print axioms compactPeriod_branchPoint_fixed

end

end MumfordUpstream.CyclicPeriodCompactCurve
