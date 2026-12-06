import MumfordUpstream.GaussianIntervalEndpointArc
import MumfordUpstream.GaussianIntervalOrbitSupport

/-! The Gaussian half-turn interval and its quarter-turn meet at
both ends with the same ordinary intersection multiplicity. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Set Metric Topology Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

private abbrev b := CoverType.gaussian
private abbrev X (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :=
  schemePointSpace (compactPeriodOver b p hp)

local instance (p : IncidenceIndex → ℂ) (hp : Function.Injective p) :
    T2Space (schemeComplexPoints (compactPeriodOver b p hp)) :=
  compactPeriodPoints_t2Space b p hp

private def reverseTime : TopCat.I ⟶ TopCat.I := affineTimePath 1 0

private def otherTime (t : unitInterval) : unitInterval :=
  ⟨1-t.val,⟨sub_nonneg.mpr t.property.2,sub_le_self _ t.property.1⟩⟩

private theorem reverseTime_value (w : TopCat.I) :
    (reverseTime w).down.val = 1-w.down.val := by
  change ((0:ℝ)-1)*w.down.val+1 = 1-w.down.val
  ring

private theorem reversed_cut (t : unitInterval) :
    reverseTime ≫ affineTimePath 0 t ≫ reverseTime = affineTimePath (otherTime t) 1 := by
  apply TopCat.ext
  intro w
  apply ULift.ext
  apply Subtype.ext
  change (reverseTime (affineTimePath 0 t (reverseTime w))).down.val = _
  rw [reverseTime_value]
  change 1-((t.val-0)*(reverseTime w).down.val+0) = (1-(1-t.val))*w.down.val+(1-t.val)
  rw [reverseTime_value]
  ring

private theorem reversed_cut_path {X : TopCat} {D : TopCat} (u : D ⟶ X)
    (t : unitInterval) (a : TopCat.I ⟶ X) (l : TopCat.I ⟶ D)
    (h : affineTimePath 0 t ≫ (reverseTime ≫ a) = l ≫ u) :
    affineTimePath (otherTime t) 1 ≫ a = (reverseTime ≫ l) ≫ u := by
  rw [← reversed_cut,Category.assoc,Category.assoc,h,Category.assoc]

private theorem affine_projection_time_injective (P : ℂ) (σ : ℝ) (hσ : σ ≠ 0) :
    Function.Injective (fun t : ℝ => finiteParameterPoint (P+(t : ℂ)*σ)) := by
  intro t s h
  exact Complex.ofReal_injective (mul_right_cancel₀ (by exact_mod_cast hσ)
    (add_left_cancel (finiteParameterPoint_injective h)))

/-- When the first quarter-turn is positive, the two original closed
rational interval classes have intersection minus twice the common
single-crossing normalization. -/
theorem compactGaussian_interval_halfTurn_quarterTurn_pairing
    (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (i j : IncidenceIndex)
    (a : TopCat.I ⟶ X p hp) (σ : ℝ) (hσ : σ ≠ 0) (hJ : p i+(σ : ℂ) = p j)
    (ha : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a t) =
      finiteParameterPoint (p i+(t.down.val : ℂ)*σ))
    (hFree : ∀ t ∈ Ioo (0 : ℝ) 1, p i+(t : ℂ)*σ ∉ range p) :
    let d := stabilizerDeck b p hp i
    let c := a ≫ d 2
    let l := a ≫ d 1
    let k := a ≫ d 3
    ∀ (h₀ : c 0 = a 0) (h₁ : c 1 = a 1) (k₀ : k 0 = l 0) (k₁ : k 1 = l 1),
      compactPeriodCurveIntersection b p hp
        (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c h₀ h₁))
        (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) l k k₀ k₁)) =
          -2 * (polarBoxOrientationScale : ℚ) := by
  intro d c l k h₀ h₁ k₀ k₁
  let ar := reverseTime ≫ a
  let X₀ := X p hp
  let π := schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
  have ha' (t : TopCat.I) : π (a t) = finiteParameterPoint (p i+(t.down.val : ℂ)*σ) := ha t
  have hc (t : TopCat.I) : π (c t) = finiteParameterPoint (p i+(t.down.val : ℂ)*σ) :=
    (compactPeriodDeckPoint_projection b p hp _ _ (a t)).trans (ha t)
  have har (t : TopCat.I) : π (ar t) = finiteParameterPoint (p j+(t.down.val : ℂ)*(-σ : ℝ)) := by
    change π (a (reverseTime t)) = _
    rw [ha',reverseTime_value,← hJ]
    congr 1
    push_cast
    ring
  have hdi (n : ℕ) : d n = stabilizerDeck b p hp i n := rfl
  have hDj (n : ℕ) : stabilizerDeck b p hp j n = d n :=
    (gaussianStabilizerDeck_eq p hp j i n).trans (hdi n).symm
  have hD (n m : ℕ) : d (n+m) = d n ≫ d m := stabilizerDeck_add b p hp i n m
  have hD4 : d 4 = 𝟙 X₀ := gaussianStabilizerDeck_four p hp i
  have hD5 : d 5 = d 1 := by
    calc
      d 5 = d 4 ≫ d 1 := hD 4 1
      _ = _ := by rw [hD4,Category.id_comp]
  have hFirst : c ≫ d 2 = a := by
    change (a ≫ d 2) ≫ d 2 = a
    rw [Category.assoc,← hD 2 2,hD4,Category.comp_id]
  have hStartL : c ≫ d 3 = l := by
    change (a ≫ d 2) ≫ d 3 = a ≫ d 1
    rw [Category.assoc,← hD 2 3,hD5]
  have hStartK : c ≫ d 1 = k := by
    change (a ≫ d 2) ≫ d 1 = a ≫ d 3
    rw [Category.assoc,← hD 2 1]
  have hEnd (n : ℕ) : ar ≫ stabilizerDeck b p hp j n = reverseTime ≫ (a ≫ d n) := by
    rw [hDj]
    exact Category.assoc _ _ _
  obtain ⟨r,hr,u,s,g₀,l₀,k₀',hs₀,hs₁,hCutL₀,hCutK₀,hStart,hArcL₀,hArcK₀,G₀,hCenter₀,hMeet₀⟩ :=
    exists_gaussianIntervalEndArc p hp i c σ hσ hc
  obtain ⟨r',hr',u',t,g₁,l₁,k₁',ht₀,ht₁,hCutL₁,hCutK₁,hEndStart,hArcL₁,hArcK₁,G₁,hCenter₁,hMeet₁⟩ :=
    exists_gaussianIntervalEndArc p hp j ar (-σ) (neg_ne_zero.mpr hσ) har
  let U : TopCat.of (ball (0 : ℂ) r) ⟶ X₀ := TopCat.ofHom u
  let U' : TopCat.of (ball (0 : ℂ) r') ⟶ X₀ := TopCat.ofHom u'
  let t' := otherTime t.down
  have hMiddle : s.down ≤ t' := by
    change s.down.val ≤ 1-t.down.val
    linarith only [hs₁,ht₁]
  have hLast : t'.val < 1 := by
    change 1-t.down.val < 1
    linarith only [ht₀]
  have hCut₀ : affineTimePath 0 s.down ≫ l = l₀ ≫ U := hStartL ▸ hCutL₀
  have hCut₁ : affineTimePath 0 s.down ≫ k = k₀' ≫ U := hStartK ▸ hCutK₀
  have hCutL₁' : affineTimePath 0 t.down ≫ (reverseTime ≫ l) = k₁' ≫ U' :=
    hEnd 1 ▸ hCutK₁
  have hCutK₁' : affineTimePath 0 t.down ≫ (reverseTime ≫ k) = l₁ ≫ U' :=
    hEnd 3 ▸ hCutL₁
  have hCut₀' := reversed_cut_path U' t.down l k₁' hCutL₁'
  have hCut₁' := reversed_cut_path U' t.down k l₁ hCutK₁'
  have hRev₀ (Y : TopCat) (f : TopCat.I ⟶ Y) : (reverseTime ≫ f) 0 = f 1 := by
    change f (affineTimePath 1 0 0) = f 1
    rw [(affineTimePath_endpoint 1 0).1]
    rfl
  have hRev₁ (Y : TopCat) (f : TopCat.I ⟶ Y) : (reverseTime ≫ f) 1 = f 0 := by
    change f (affineTimePath 1 0 1) = f 0
    rw [(affineTimePath_endpoint 1 0).2]
    rfl
  let : ContractibleSpace (ball (0 : ℂ) r) :=
    (convex_ball (0 : ℂ) r).contractibleSpace ⟨0,mem_ball_self hr⟩
  let : ContractibleSpace (ball (0 : ℂ) r') :=
    (convex_ball (0 : ℂ) r').contractibleSpace ⟨0,mem_ball_self hr'⟩
  obtain ⟨z,hz,hZ⟩ := periodPathsDifference_replace_both_arcs U U' l k k₀ k₁
    s.down t' s.down t' hMiddle hMiddle l₀ k₀' g₀ (reverseTime ≫ k₁') (reverseTime ≫ l₁) g₁
    hCut₀ hCut₁ hCut₀' hCut₁' hStart.symm
    ((hRev₁ _ l₁).trans (hEndStart.trans (hRev₁ _ k₁').symm))
    hArcL₀ hArcK₀ (hArcL₁.trans (hRev₀ _ l₁).symm) (hArcK₁.trans (hRev₀ _ k₁').symm)
  let A : Bool → (TopCat.I ⟶ X₀)
    | false => g₀ ≫ U
    | true => g₁ ≫ U'
  let M := (compactPeriodVariety b p hp).analyticSpace
  let dim := (compactPeriodVariety b p hp).complexDimension
  let hd := compactPeriod_complexDimension b p hp
  have hChange (v w w' P : TopCat.I ⟶ X₀) (h : w = w')
      (G : IntervalEndCrossing (M := M) dim hd v w P) :
      ∃ G' : IntervalEndCrossing (M := M) dim hd v w' P, G'.P = G.P := by
    subst w'
    exact ⟨G,rfl⟩
  obtain ⟨G₀',hG₀⟩ := hChange c (c ≫ d 2) a (A false) hFirst G₀
  obtain ⟨G₁',hG₁⟩ := hChange ar (ar ≫ stabilizerDeck b p hp j 2) (reverseTime ≫ c) (A true)
    (hEnd 2) G₁
  let G (j : Bool) : IntervalEndCrossing (M := M) dim hd (twoEndAxis a c j) (twoEndOther a c j) (A j) :=
    match j with
    | false => G₀'
    | true => G₁'
  have hG₀Center : (G false).P.toFun 0 = c s := (congrArg (fun f : OpenPartialHomeomorph (ℝ × ℝ) M => f.toFun 0) hG₀).trans hCenter₀
  have hG₁Center : (G true).P.toFun 0 = ar t := (congrArg (fun f : OpenPartialHomeomorph (ℝ × ℝ) M => f.toFun 0) hG₁).trans hCenter₁
  have hDistinct : (G false).P.toFun 0 ≠ (G true).P.toFun 0 := by
    intro h
    have he := congrArg π (hG₀Center.symm.trans (h.trans hG₁Center))
    change π (c s) = π (a (reverseTime t)) at he
    rw [hc,ha',reverseTime_value] at he
    have eq := affine_projection_time_injective (p i) σ hσ he
    linarith only [hs₁,ht₁,eq]
  have hCenters : Function.Injective (fun j => (G j).P.toFun 0) := by
    intro x y h
    cases x <;> cases y
    · rfl
    · exact False.elim (hDistinct h)
    · exact False.elim (hDistinct h.symm)
    · rfl
  have hMeet (e : Bool) (v : TopCat.I) (hv : A e v ∈ range a ∪ range c) :
      A e v = (G e).P.toFun 0 := by
    cases e
    · exact (hMeet₀ v (by rw [hFirst,union_comm]; exact hv)).trans
        (congrArg (fun f : OpenPartialHomeomorph (ℝ × ℝ) M => f.toFun 0) hG₀).symm
    · have hRange : range ar ∪ range (reverseTime ≫ c) = range a ∪ range c :=
        range_twoEndAxisOther a c true
      have hIn : A true v ∈ range ar ∪ range (ar ≫ stabilizerDeck b p hp j 2) := by
        rw [hEnd 2,hRange]
        exact hv
      exact (hMeet₁ v hIn).trans (congrArg (fun f : OpenPartialHomeomorph (ℝ × ℝ) M => f.toFun 0) hG₁).symm
  have hSep : Disjoint (range a ∪ range c)
      (range (affineTimePath s.down t' ≫ k) ∪ range (affineTimePath s.down t' ≫ l)) := by
    have h (n k : ℕ) (hn : n < 4) (hk : k < 4) (he : n ≠ k) :=
      gaussianIntervalOrbit_disjoint_interior p hp i a σ hσ ha hFree n k hn hk he
        s.down t' hs₀ hLast hMiddle
    apply disjoint_union_left.mpr
    constructor <;> apply disjoint_union_right.mpr
    · constructor
      · simpa only [stabilizerDeck_zero,Category.comp_id] using h 0 3 (by decide) (by decide) (by decide)
      · simpa only [stabilizerDeck_zero,Category.comp_id] using h 0 1 (by decide) (by decide) (by decide)
    · exact ⟨h 2 3 (by decide) (by decide) (by decide),h 2 1 (by decide) (by decide) (by decide)⟩
  exact compactCurveIntervalDifference_twoEndpoint_pairing (M := M) dim hd a c l k h₀ h₁ k₀ k₁
    (affineTimePath s.down t' ≫ k) (affineTimePath s.down t' ≫ l) A G hCenters hSep hMeet z hz hZ

#print axioms compactGaussian_interval_halfTurn_quarterTurn_pairing

end

end MumfordUpstream.CyclicPeriodCompactCurve
