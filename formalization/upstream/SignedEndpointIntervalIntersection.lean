import MumfordUpstream.TwoEndpointIntervalIntersection
import MumfordUpstream.CyclicPeriodSupportedIntersection

/-! Signed contributions from either or both endpoint arcs, with a
single Poincaré dual on the original compact curve. -/

namespace MumfordUpstream

open CategoryTheory Set Metric TopologicalSpace Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.CycleClass.Geometric
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeChainD.Cycles
open OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeScalarChains.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Duality.Poincare
open scoped Manifold

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev sq (r : ℝ) := Icc (-r) r ×ˢ Icc (-r) r
private abbrev strip (r : ℝ) := Ioo (-r) r ×ˢ Ioo (-(r/2)) (r/2)
private abbrev h1 (X : TopCat) := (Evaluation.singularScalarChains (R := ℚ) X).homology 1

/-- Orient either of the two specified edges away from the given
endpoint. -/
def outgoingIntervalEdge {X : TopCat.{0}} (a c : TopCat.I ⟶ X) (last swap : Bool) : TopCat.I ⟶ X :=
  match last, swap with
  | false, false => a
  | false, true => c
  | true, false => affineTimePath 1 0 ≫ a
  | true, true => affineTimePath 1 0 ≫ c

private theorem outgoing_range {X : TopCat.{0}} (a c : TopCat.I ⟶ X) (last swap : Bool) :
    range (outgoingIntervalEdge a c last swap) ∪ range (outgoingIntervalEdge a c last (!swap)) =
      range a ∪ range c := by
  cases last <;> cases swap
  · rfl
  · exact union_comm _ _
  · exact range_twoEndAxisOther _ _ true
  · exact (union_comm _ _).trans (range_twoEndAxisOther _ _ true)

private theorem outgoing_ends {X : TopCat.{0}} (a c : TopCat.I ⟶ X)
    (h₀ : c 0 = a 0) (h₁ : c 1 = a 1) (last swap : Bool) :
    outgoingIntervalEdge a c last (!swap) 0 = outgoingIntervalEdge a c last swap 0 ∧
      outgoingIntervalEdge a c last (!swap) 1 = outgoingIntervalEdge a c last swap 1 := by
  have hR (f : TopCat.I ⟶ X) : (affineTimePath 1 0 ≫ f) 0 = f 1 ∧
        (affineTimePath 1 0 ≫ f) 1 = f 0 := by
    have he₀ : affineTimePath 1 0 0 = (1 : TopCat.I) := (affineTimePath_endpoint 1 0).1.trans rfl
    have he₁ : affineTimePath 1 0 1 = (0 : TopCat.I) := (affineTimePath_endpoint 1 0).2.trans rfl
    exact ⟨congrArg (fun t : TopCat.I => f t) he₀,congrArg (fun t : TopCat.I => f t) he₁⟩
  cases last <;> cases swap
  · exact ⟨h₀,h₁⟩
  · exact ⟨h₀.symm,h₁.symm⟩
  · exact ⟨(hR c).1.trans (h₁.trans (hR a).1.symm),(hR c).2.trans (h₀.trans (hR a).2.symm)⟩
  · exact ⟨(hR a).1.trans (h₁.symm.trans (hR c).1.symm),
      (hR a).2.trans (h₀.symm.trans (hR c).2.symm)⟩

private theorem outgoing_class {X : TopCat.{0}} (a c : TopCat.I ⟶ X)
    (h₀ : c 0 = a 0) (h₁ : c 1 = a 1) (last swap : Bool) :
    let e := outgoing_ends a c h₀ h₁ last swap
    let z := ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c h₀ h₁)
    ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ)
      (outgoingIntervalEdge a c last swap) (outgoingIntervalEdge a c last (!swap)) e.1 e.2) =
      if last = swap then z else -z := by
  cases last <;> cases swap
  · simp [outgoingIntervalEdge]
  · exact periodPathsDifference_swap a c h₀ h₁
  · exact periodPathsDifference_affineReverse a c h₀ h₁ _ _
  · have hv := periodPathsDifference_affineReverse c a h₀.symm h₁.symm
      (outgoing_ends a c h₀ h₁ true true).1 (outgoing_ends a c h₀ h₁ true true).2
    have he := congrArg Neg.neg (periodPathsDifference_swap a c h₀ h₁)
    exact hv.trans (he.trans (neg_neg _))

private theorem evaluateOutwardArcs
    {X : TopCat.{0}} (A : Set X) (α : relativeSingularCohomology Q X A 1)
    (p q g h : TopCat.I ⟶ X) (hp : ∀ t, p t ∈ A) (hq : ∀ t, q t ∈ A)
    (hg₀ : g 0 ∈ A) (hg₁ : g 1 ∈ A) (hh₀ : h 0 ∈ A) (hh₁ : h 1 ∈ A)
    (z : ChainRepresentatives.chainCycles (Evaluation.singularScalarChains (R := ℚ) X) 1)
    (hz : z.val = periodEdge (R := ℚ) p-periodEdge (R := ℚ) q +
        periodEdge (R := ℚ) g-periodEdge (R := ℚ) h)
    (v : h1 X) (hv : ChainRepresentatives.chainClass _ 1 z = v)
    (s t : ℚ)
    (hs : relativeHomologyEvaluation Q X A 1 α
      (ChainRepresentatives.chainClass _ 1 (relativePathCycle g hg₀ hg₁)) = s)
    (ht : relativeHomologyEvaluation Q X A 1 α
      (ChainRepresentatives.chainClass _ 1 (relativePathCycle h hh₀ hh₁)) = t) :
    Evaluation.singularEvaluation Q X 1 (relativeCohomologyInclusion Q X A 1 α) v = s-t := by
  let E := Evaluation.singularEvaluation Q X 1 (relativeCohomologyInclusion Q X A 1 α)
  have he := relativeHomologyEvaluation_outward_arcs_of_two_tails A α p q g h hp hq hg₀ hg₁ hh₀ hh₁ z hz
  exact (congrArg E hv).symm.trans (he.trans (congrArg₂ (·-·) hs ht))

private theorem ordinary_evaluation_of_signed_stage
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
    [ChartedSpace (Fin 1 → ℂ) M] [IsManifold 𝓘(ℂ,Fin 1 → ℂ) 1 M]
    (U : Opens M) (K : Compacts U) (α : relativeSingularCohomology Q (TopCat.of U) (K : Set U)ᶜ 1)
    (u : h1 (TopCat.of U)) (x y : h1 (TopCat.of M))
    (hα : CompactSupportCohomology.compactSupportCohomologyι Q (TopCat.of U) K 1 α =
      (Manifold.complexManifoldPoincareDuality 1 (M := U) 1 1 rfl).inv u)
    (hPush : singularHomologyPushforward (R := ℚ) (subspaceInclusion (TopCat.of M) (U : Set M)) 1 u = x)
    (s : ℚ)
    (hEval : Evaluation.singularEvaluation Q (TopCat.of M) 1
        (relativeCohomologyInclusion Q (TopCat.of M)
          (CompactSupportExcision.openSupportImage (X := TopCat.of M) U K : Set M)ᶜ 1
          ((CompactSupportExcision.compactSupportOpenStageIso (X := TopCat.of M) U K 1).inv α)) y = s) :
    Evaluation.singularEvaluation Q (TopCat.of M) 1
      ((Manifold.compactComplexManifoldPoincareDuality 1 (M := M) 1 1 rfl).inv x) y = s := by
  let D := Manifold.compactComplexManifoldPoincareDuality 1 (M := M) 1 1 rfl
  let E := Evaluation.singularEvaluation Q (TopCat.of M) 1
  have hDual := compactCurvePoincareDual_openStage 1 rfl U u K α hα
  have h := hDual.trans (congrArg (fun z => D.inv z) hPush)
  exact (congrArg (fun a => E a y) h).symm.trans hEval

/-- Either endpoint may have a transverse crossing or a disjoint
replacement. The relative signs are those of the outward path
directions, and the terminal circle enters with coefficient minus
one in the original homology class. -/
theorem compactCurveIntervalDifference_signedEndpoint_pairing
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
    [ChartedSpace (Fin 1 → ℂ) M] [IsManifold 𝓘(ℂ,Fin 1 → ℂ) 1 M]
    (a c : TopCat.I ⟶ TopCat.of M) (ha₀ : c 0 = a 0) (ha₁ : c 1 = a 1)
    (p q : TopCat.I ⟶ TopCat.of M) (A : Bool → (TopCat.I ⟶ TopCat.of M))
    (active flip : Bool → Bool)
    (G : ∀ i : {i : Bool // active i = true}, IntervalEndCrossing 1 rfl
      (outgoingIntervalEdge a c i.val (flip i.val)) (outgoingIntervalEdge a c i.val (!(flip i.val))) (A i.val))
    (hCenters : Function.Injective (fun i => (G i).P 0))
    (hSep : Disjoint (range a ∪ range c) (range p ∪ range q))
    (hMeet : ∀ i (w : TopCat.I), A i w ∈ range a ∪ range c →
      ∃ h : active i = true, A i w = (G ⟨i,h⟩).P 0)
    (z : ChainRepresentatives.chainCycles (Evaluation.singularScalarChains (R := ℚ) (TopCat.of M)) 1)
    (hz : z.val = periodEdge (R := ℚ) p-periodEdge (R := ℚ) q +
      periodEdge (R := ℚ) (A false)-periodEdge (R := ℚ) (A true)) :
    let s (i : Bool) : ℚ := if active i then
        if i = flip i then polarBoxOrientationScale else -polarBoxOrientationScale else 0
    Evaluation.singularEvaluation Q (TopCat.of M) 1
      ((Manifold.compactComplexManifoldPoincareDuality 1 (M := M) 1 1 rfl).inv
        (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c ha₀ ha₁)))
      (ChainRepresentatives.chainClass _ 1 z) = s false - s true := by
  intro s
  let X := TopCat.of M
  let T : Set M := range p ∪ range q
  let F : Set M := T ∪ (range (A false) ∪ range (A true))
  let S : Set M := range a ∪ range c
  let I := {i : Bool // active i = true}
  let P (i : I) := (G i).P
  let J (i : I) : Set M := T ∪ range (A (!i.val))
  have : CompactSpace TopCat.I := inferInstanceAs (CompactSpace (ULift unitInterval))
  have hT : IsClosed T := ((isCompact_range p.hom.continuous).union (isCompact_range q.hom.continuous)).isClosed
  have hF : IsClosed F := hT.union
    ((isCompact_range (A false).hom.continuous).union (isCompact_range (A true).hom.continuous)).isClosed
  have hJ (i : I) : IsClosed (J i) := hT.union (isCompact_range (A (!i.val)).hom.continuous).isClosed
  have hG₀ (i : I) : (0 : ℝ × ℝ) ∈ sq (G i).R :=
    let h := (G i).radius_pos.le
    ⟨⟨neg_nonpos.mpr h,h⟩,⟨neg_nonpos.mpr h,h⟩⟩
  have hCenter (i : I) : P i 0 ∈ S := by
    obtain ⟨h,he⟩ := (G i).forward 0 (hG₀ i).1
    change P i 0 ∈ range a ∪ range c
    rw [← outgoing_range a c i.val (flip i.val)]
    exact Or.inl ⟨_,he.symm⟩
  have hNoCenter (i : I) : P i 0 ∉ J i := by
    rintro (h | ⟨w,hw⟩)
    · exact Set.disjoint_left.mp hSep (hCenter i) h
    · obtain ⟨hj,he⟩ := hMeet (!i.val) w (hw.symm ▸ hCenter i)
      have hEq := congrArg Subtype.val (hCenters (he.symm.trans hw))
      change (!i.val) = i.val at hEq
      cases h : i.val <;> simp [h] at hEq
  let rMax (i : I) := min (G i).R (min (-(G i).θ) (G i).ψ)
  have hMax (i : I) : 0 < rMax i := lt_min (G i).radius_pos
    (lt_min (neg_pos.mpr (G i).theta_neg) (G i).psi_pos)
  obtain ⟨R,hR,hPair⟩ := exists_disjoint_crossing_squares P (fun i => (G i).box (hG₀ i))
    hCenters rMax hMax J hJ hNoCenter
  have hSub (i : I) : sq (R i) ⊆ sq (G i).R := by
    rintro z ⟨h₀,h₁⟩
    have leR := (hR i).2.1.trans (min_le_left _ _)
    exact ⟨Icc_subset_Icc (neg_le_neg leR) leR h₀,Icc_subset_Icc (neg_le_neg leR) leR h₁⟩
  have hθR (i : I) : (G i).θ ≤ -(R i/2) := by
    have h : R i ≤ -(G i).θ := (hR i).2.1.trans ((min_le_right (G i).R _).trans (min_le_left _ _))
    linarith only [h,(hR i).1]
  have hψR (i : I) : R i/2 ≤ (G i).ψ := by
    have h : R i ≤ (G i).ψ := (hR i).2.1.trans ((min_le_right (G i).R _).trans (min_le_right _ _))
    linarith only [h,(hR i).1]
  have hHor (i : I) (v : ℝ × ℝ) (hv : v ∈ sq (R i)) (h : P i v ∈ S) : v.2 = 0 := by
    change P i v ∈ range a ∪ range c at h
    rw [← outgoing_range a c i.val (flip i.val)] at h
    rcases h with h | ⟨w,hw⟩
    · exact (G i).axis v (hSub i hv) h
    · exact False.elim ((G i).avoid w ⟨v,hSub i hv,hw.symm⟩)
  have hVert (i : I) (v : ℝ × ℝ) (hv : v ∈ sq (R i)) (h : P i v ∈ F) : v.1 = 0 := by
    have hA : P i v ∈ range (A i.val) := by
      have hn : P i v ∉ J i := fun h => Set.disjoint_left.mp (hR i).2.2.2 ⟨v,hv,rfl⟩ h
      have hOther (j : Bool) (h : P i v ∈ range (A j)) : P i v ∈ range (A i.val) := by
        by_cases he : j = i.val
        · exact he ▸ h
        · have hn' : (!i.val) = j := by
            generalize hi : i.val = y at he ⊢
            cases y <;> cases j <;> first | rfl | exact False.elim (he rfl)
          exact False.elim (hn (Or.inr (hn'.symm ▸ h)))
      rcases h with h | h | h
      · exact False.elim (hn (Or.inl h))
      · exact hOther false h
      · exact hOther true h
    obtain ⟨w,hw⟩ := hA
    rw [(G i).arc] at hw
    exact ((branchDiskCircleArc_polarCoordinates (X := X) (G i).u (G i).injective (G i).q
      (G i).q_ne (G i).q_lt (G i).θ (G i).ψ (P i) (R i)
      (fun v hv => (G i).polar v (hSub i hv)) v hv w).mp hw.symm).1
  have hMeet' : S ∩ F ⊆ ⋃ i, P i '' (Ioo (-R i) (R i) ×ˢ Ioo (-R i) (R i)) := by
    have h (i : Bool) (w : TopCat.I) (hw : A i w ∈ S) :
        A i w ∈ ⋃ j, P j '' (Ioo (-R j) (R j) ×ˢ Ioo (-R j) (R j)) := by
      obtain ⟨hi,he⟩ := hMeet i w hw
      let j : I := ⟨i,hi⟩
      have hj := (hR j).1
      exact Set.mem_iUnion.mpr ⟨j,0,⟨⟨neg_lt_zero.mpr hj,hj⟩,⟨neg_lt_zero.mpr hj,hj⟩⟩,he.symm⟩
    rintro v ⟨hv,hvT | ⟨w,rfl⟩ | ⟨w,rfl⟩⟩
    · exact False.elim (Set.disjoint_left.mp hSep hv hvT)
    · exact h false w hv
    · exact h true w hv
  obtain ⟨U,hU,hSect,hUF⟩ := exists_crossing_carrier_avoiding_path_support P R (fun i => R i/2)
    (fun i => half_pos (hR i).1) (fun i => half_lt_self (hR i).1) (fun i => (hR i).2.2.1)
    hPair S F hF hHor hVert hMeet'
  let j := subspaceInclusion X (U : Set M)
  let aU : TopCat.I ⟶ TopCat.of U :=
    TopCat.ofHom ⟨fun t => ⟨a t,hU (Or.inl (mem_range_self t))⟩,a.hom.continuous.subtype_mk _⟩
  let cU : TopCat.I ⟶ TopCat.of U :=
    TopCat.ofHom ⟨fun t => ⟨c t,hU (Or.inr (mem_range_self t))⟩,c.hom.continuous.subtype_mk _⟩
  have h₀U : cU 0 = aU 0 := Subtype.ext ha₀
  have h₁U : cU 1 = aU 1 := Subtype.ext ha₁
  let zU := ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) aU cU h₀U h₁U)
  obtain ⟨K,α,hα,_⟩ := complexCurvePoincareDual_has_compact_stage 1 (M := U) rfl zU
  let L := CompactSupportExcision.openSupportImage (X := X) U K
  let αM := (CompactSupportExcision.compactSupportOpenStageIso (X := X) U K 1).inv α
  have hLU : (L : Set M) ⊆ U := CompactSupportExcision.openSupportImage_subset (X := X) U K
  have hSq (i : I) (v : ℝ × ℝ)
      (hv : v ∈ (({0} : Set ℝ) ×ˢ Ioo (-(R i/2)) (R i/2))) : v ∈ sq (R i) := by
    have h₀ : v.1 = 0 := hv.1
    have h₁ := (half_lt_self (hR i).1).le
    exact ⟨by rw [h₀]; exact ⟨neg_nonpos.mpr (hR i).1.le,(hR i).1.le⟩,
      ⟨(neg_le_neg h₁).trans hv.2.1.le,hv.2.2.le.trans h₁⟩⟩
  have hNoTail (v : M) (hv : v ∈ T) : v ∉ (L : Set M) := by
    intro h
    obtain ⟨i,w,hw,rfl⟩ := Set.mem_iUnion.mp (hUF ⟨hLU h,Or.inl hv⟩)
    exact Set.disjoint_left.mp (hR i).2.2.2 ⟨w,hSq i w hw,rfl⟩ (Or.inl hv)
  have hArcMem (i : Bool) (w : TopCat.I) : A i w ∈ F := by
    cases i
    · exact Or.inr (Or.inl (mem_range_self w))
    · exact Or.inr (Or.inr (mem_range_self w))
  have hCov (i : Bool) (w : TopCat.I) (hw : A i w ∈ U) :
      ∃ (k : I) (z : strip (R k)), k.val = i ∧ P k z.val = A i w := by
    obtain ⟨k,z,hz,he⟩ := Set.mem_iUnion.mp (hUF ⟨hw,hArcMem i w⟩)
    have hki : k.val = i := by
      by_contra hn
      have hOpp : (!k.val) = i := by
        generalize hx : k.val = y at hn ⊢
        cases y <;> cases i <;> first | rfl | exact False.elim (hn rfl)
      exact Set.disjoint_left.mp (hR k).2.2.2 ⟨z,hSq k z hz,he⟩
        (Or.inr ⟨w,by rw [hOpp]⟩)
    have hz₀ : z.1 = 0 := hz.1
    exact ⟨k,⟨z,⟨by rw [hz₀]; exact ⟨neg_lt_zero.mpr (hR k).1,(hR k).1⟩,hz.2⟩⟩,hki,he⟩
  have hEach (i : Bool) :
      ∃ (hA₀ : A i 0 ∈ (L : Set M)ᶜ) (hA₁ : A i 1 ∈ (L : Set M)ᶜ),
        relativeHomologyEvaluation Q X (L : Set M)ᶜ 1 αM
          (ChainRepresentatives.chainClass _ 1 (relativePathCycle (A i) hA₀ hA₁)) = s i := by
    by_cases hi : active i = true
    · let k : I := ⟨i,hi⟩
      let y := outgoingIntervalEdge aU cU i (flip i)
      let w := outgoingIntervalEdge aU cU i (!(flip i))
      let hEnd := outgoing_ends aU cU h₀U h₁U i (flip i)
      have hProj (b : Bool) (t : TopCat.I) :
          (outgoingIntervalEdge aU cU i b t).val = outgoingIntervalEdge a c i b t := by
        cases i <;> cases b <;> rfl
      have hCov' (t : TopCat.I) (ht : A i t ∈ U) :
          ∃ z : strip (R k), P k z.val = A i t := by
        obtain ⟨k',z,he,hz⟩ := hCov i t ht
        have he' : k' = k := Subtype.ext he
        subst k'
        exact ⟨z,hz⟩
      let t₀ := ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) y w hEnd.1 hEnd.2)
      have hOrient := outgoing_class aU cU h₀U h₁U i (flip i)
      change t₀ = if i = flip i then zU else -zU at hOrient
      let D := Manifold.complexManifoldPoincareDuality 1 (M := U) 1 1 rfl
      by_cases hh : i = flip i
      · have he : t₀ = zU := hOrient.trans (if_pos hh)
        have hα' := hα.trans (congrArg (fun z => D.inv z) he.symm)
        obtain ⟨hh₀,hh₁,hJ⟩ := (G k).eval_compactStage U K α y w hEnd.1 hEnd.2 (hProj _) (hProj _)
          hα' (R k) (hR k).1 (hSub k) (hR k).2.2.1 (hθR k) (hψR k) (hSect k) hCov'
        have hs : s i = (polarBoxOrientationScale : ℚ) := (if_pos hi).trans (if_pos hh)
        exact ⟨hh₀,hh₁,hJ.trans hs.symm⟩
      · have he : t₀ = -zU := hOrient.trans (if_neg hh)
        have hDE : D.inv t₀ = -D.inv zU := (congrArg (fun z => D.inv z) he).trans (map_neg D.inv.hom _)
        have hα' := hα.trans ((neg_eq_iff_eq_neg.mpr hDE).symm)
        obtain ⟨hh₀,hh₁,hJ⟩ := (G k).eval_negative_compactStage U K α y w hEnd.1 hEnd.2
          (hProj _) (hProj _) hα' (R k) (hR k).1 (hSub k) (hR k).2.2.1 (hθR k) (hψR k) (hSect k) hCov'
        have hs : s i = -(polarBoxOrientationScale : ℚ) := (if_pos hi).trans (if_neg hh)
        exact ⟨hh₀,hh₁,hJ.trans hs.symm⟩
    · have hOut (w : TopCat.I) : A i w ∉ (L : Set M) := by
        intro hw
        obtain ⟨k,z,he,_⟩ := hCov i w (hLU hw)
        exact hi (he ▸ k.property)
      have hs : s i = 0 := if_neg hi
      refine ⟨hOut 0,hOut 1,?_⟩
      have h := relativeHomologyEvaluation_edge_eq_zero_of_range (X := X) (L : Set M)ᶜ αM (A i) hOut
      exact h.trans hs.symm
  obtain ⟨hA₀,hA₁,hEval₀⟩ := hEach false
  obtain ⟨hB₀,hB₁,hEval₁⟩ := hEach true
  have hTP (w : TopCat.I) : p w ∈ (L : Set M)ᶜ := hNoTail _ (Or.inl (mem_range_self w))
  have hTQ (w : TopCat.I) : q w ∈ (L : Set M)ᶜ := hNoTail _ (Or.inr (mem_range_self w))
  let y := ChainRepresentatives.chainClass _ 1 z
  have hAbs := evaluateOutwardArcs (X := X) (L : Set M)ᶜ αM p q (A false) (A true)
    hTP hTQ hA₀ hA₁ hB₀ hB₁ z hz y rfl (s false) (s true) hEval₀ hEval₁
  have hPush : singularHomologyPushforward (R := ℚ) j 1 zU =
      ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c ha₀ ha₁) := by
    change singularHomologyPushforward (R := ℚ) j 1
      (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) aU cU h₀U h₁U)) = _
    rw [singularHomologyPushforward_class]
    apply congrArg (ChainRepresentatives.chainClass _ 1)
    apply Subtype.ext
    change (singularScalarChainMap (R := ℚ) j).f 1
      (periodEdge (R := ℚ) cU-periodEdge (R := ℚ) aU) = periodEdge (R := ℚ) c-periodEdge (R := ℚ) a
    rw [map_sub,periodEdge_pushforward,periodEdge_pushforward]
    rfl
  exact ordinary_evaluation_of_signed_stage U K α zU _ _ hα hPush _ hAbs

/-- The signed endpoint formula with an explicitly identified
complex dimension, as used by a native projective curve. -/
theorem compactCurveIntervalDifference_signedEndpoint_pairing_dim
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
    (d : ℕ) (hd : d = 1) [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ,Fin d → ℂ) 1 M]
    (a c : TopCat.I ⟶ TopCat.of M) (ha₀ : c 0 = a 0) (ha₁ : c 1 = a 1)
    (p q : TopCat.I ⟶ TopCat.of M) (A : Bool → (TopCat.I ⟶ TopCat.of M))
    (active flip : Bool → Bool)
    (G : ∀ i : {i : Bool // active i = true}, IntervalEndCrossing d hd
      (outgoingIntervalEdge a c i.val (flip i.val)) (outgoingIntervalEdge a c i.val (!(flip i.val))) (A i.val))
    (hCenters : Function.Injective (fun i => (G i).P 0))
    (hSep : Disjoint (range a ∪ range c) (range p ∪ range q))
    (hMeet : ∀ i (w : TopCat.I), A i w ∈ range a ∪ range c →
      ∃ h : active i = true, A i w = (G ⟨i,h⟩).P 0)
    (z : ChainRepresentatives.chainCycles (Evaluation.singularScalarChains (R := ℚ) (TopCat.of M)) 1)
    (hz : z.val = periodEdge (R := ℚ) p-periodEdge (R := ℚ) q +
      periodEdge (R := ℚ) (A false)-periodEdge (R := ℚ) (A true)) :
    let s (i : Bool) : ℚ := if active i then
        if i = flip i then polarBoxOrientationScale else -polarBoxOrientationScale else 0
    Evaluation.singularEvaluation Q (TopCat.of M) 1
      ((Manifold.compactComplexManifoldPoincareDuality d (M := M) 1 1
        (congrArg (2 * ·) hd).symm).inv
        (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c ha₀ ha₁)))
      (ChainRepresentatives.chainClass _ 1 z) = s false - s true := by
  subst d
  exact compactCurveIntervalDifference_signedEndpoint_pairing a c ha₀ ha₁ p q A active flip
    G hCenters hSep hMeet z hz

#print axioms compactCurveIntervalDifference_signedEndpoint_pairing
#print axioms compactCurveIntervalDifference_signedEndpoint_pairing_dim

end

end MumfordUpstream
