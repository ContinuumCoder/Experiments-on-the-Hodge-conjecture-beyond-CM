import MumfordUpstream.EisensteinDisplacedEndpoint
import MumfordUpstream.EisensteinFirstTranslateDiagonal

/-! The translated compact interval pairs through its terminal branch
disk after upper-half-plane displacement. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Set Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.EvaluationNaturality

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

private abbrev b := CoverType.eisenstein
variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
private abbrev X := schemePointSpace (compactPeriodOver b p hp)
private abbrev V := compactPeriodVariety b p hp
private abbrev M := (V p hp).analyticSpace
private abbrev d := (V p hp).complexDimension
private abbrev D := compactPeriodPositiveDeck b p hp

private theorem reflectedSlice (F : C(closedIntervalSquare,X p hp)) (v : unitInterval) :
    periodSquareSlice (F.comp reflectedPeriodSquare) v = affineTimePath 1 0 ≫ periodSquareSlice F v := by
  apply TopCat.ext
  intro w
  apply congrArg F
  apply Subtype.ext
  change (1-w.down.val,v.val) = ((affineTimePath 1 0 w).down.val,v.val)
  rw [periodReverseTime_value]

private theorem transportEndArc
    {a c l k l' k' : TopCat.I ⟶ X p hp} (hl : l = l') (hk : k = k') (P : Prop)
    (h : ∃ A : NativePeriodEndArc l k,
      ∃ G : P → IntervalEndCrossing (M := M p hp) (d p hp) (compactPeriod_complexDimension b p hp) c a A.arc,
        ∀ w : TopCat.I, A.arc w ∈ range a ∪ range c → ∃ h : P, A.arc w = (G h).P 0) :
    ∃ A : NativePeriodEndArc l' k',
      ∃ G : P → IntervalEndCrossing (M := M p hp) (d p hp) (compactPeriod_complexDimension b p hp) c a A.arc,
        ∀ w : TopCat.I, A.arc w ∈ range a ∪ range c → ∃ h : P, A.arc w = (G h).P 0 := by
  subst l'
  subst k'
  exact h

theorem compactEisenstein_secondTranslate_diagonal_of_square
    (i j : IncidenceIndex) (A σ ε : ℝ) (hσ : 0 < σ) (hε : 0 < ε)
    (hi : p i = (A : ℂ)) (hj : p j = ((A+σ : ℝ) : ℂ))
    (a : TopCat.I ⟶ X p hp)
    (ha : ∀ w : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a w) =
      finiteParameterPoint ((A : ℂ)+(w.down.val : ℂ)*σ))
    (F : C(closedIntervalSquare,X p hp)) (hBottom : periodSquareSlice F 0 = a)
    (hSide : ∀ v : unitInterval, periodSquareSlice F v 0 = a 0 ∧ periodSquareSlice F v 1 = a 1)
    (hProjection : ∀ s : closedIntervalSquare,
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (F s) =
        finiteParameterPoint (displacedRealInterval A σ ε s.val))
    (h₀ : D p hp 2 (a 0) = a 0) (h₁ : D p hp 2 (a 1) = a 1) :
    let z := ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) a (D p hp 2) h₀ h₁)
    compactPeriodCurveIntersection b p hp z (singularHomologyPushforward (R := ℚ) (D p hp 2) 1 z) =
      -(polarBoxOrientationScale : ℚ) := by
  let f := D p hp 2
  let g := D p hp 4
  let c := a ≫ f
  let Fr := F.comp reflectedPeriodSquare
  let ar := affineTimePath 1 0 ≫ a
  let π := schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
  have hReal (w : TopCat.I) : π (a w) = finiteParameterPoint (p i+(w.down.val : ℂ)*σ) := by
    rw [hi]; exact ha w
  have hRev (w : TopCat.I) : π (ar w) = finiteParameterPoint (p j+(w.down.val : ℂ)*(-σ : ℝ)) := by
    change π (a (affineTimePath 1 0 w)) = _
    have hπa (w : TopCat.I) : π (a w) = finiteParameterPoint ((A : ℂ)+(w.down.val : ℂ)*σ) := ha w
    rw [hπa,periodReverseTime_value,hj]
    push_cast
    congr 1
    ring
  have hBound (s : closedIntervalSquare) (hs : s.val.1 ≤ 1/2) :
      π (F s) = finiteParameterPoint (p i+(s.val.1 : ℂ)*(σ+((ε*s.val.2 : ℝ) : ℂ)*Complex.I)) := by
    rw [hi]
    exact (hProjection s).trans (congrArg finiteParameterPoint (displacedRealInterval_left_segment A σ ε _ _ hs))
  have hRefl (s : closedIntervalSquare) (hs : s.val.1 ≤ 1/2) :
      π (Fr s) = finiteParameterPoint (p j+(s.val.1 : ℂ)*(((-σ : ℝ) : ℂ)+((ε*s.val.2 : ℝ) : ℂ)*Complex.I)) := by
    rw [hj,Complex.ofReal_neg]
    exact (hProjection (reflectedPeriodSquare s)).trans
      (congrArg finiteParameterPoint (displacedRealInterval_right_segment A σ ε _ _ hs))
  have hRevBottom : periodSquareSlice Fr 0 = ar := by
    rw [reflectedSlice,hBottom]
  have hRevSide (v : unitInterval) : periodSquareSlice Fr v 0 = ar 0 := by
    rw [reflectedSlice]
    change periodSquareSlice F v (affineTimePath 1 0 0) = a (affineTimePath 1 0 0)
    rw [(affineTimePath_endpoint 1 0).1]
    exact (hSide v).2
  obtain ⟨δL,hδL,hδL',hL⟩ := exists_eisenstein_secondTranslateEnd p hp i a σ ε hσ.ne' hε
    hReal F hBottom (fun v => (hSide v).1) hBound
  obtain ⟨δR,hδR,hδR',hR⟩ := exists_eisenstein_secondTranslateEnd p hp j ar (-σ) ε
    (neg_ne_zero.mpr hσ.ne') hε hRev Fr hRevBottom hRevSide hRefl
  let v₀ := min δL δR / 2
  have hVp : 0 < v₀ := half_pos (lt_min hδL hδR)
  have hV₀ : v₀ ≤ min δL δR := (half_lt_self (lt_min hδL hδR)).le
  have hVL : v₀ ≤ δL := hV₀.trans (min_le_left _ _)
  have hVR : v₀ ≤ δR := hV₀.trans (min_le_right _ _)
  let v : unitInterval := ⟨v₀,⟨hVp.le,hVL.trans (by linarith)⟩⟩
  let l := periodSquareSlice F v ≫ f
  let k := periodSquareSlice F v ≫ g
  obtain ⟨L,crossLeft,hML⟩ := hL ⟨v₀,hVp,hVL⟩
  have hRightPath (e : X p hp ⟶ X p hp) :
      periodSquareSlice Fr v ≫ e = affineTimePath 1 0 ≫ (periodSquareSlice F v ≫ e) := by
    rw [reflectedSlice,Category.assoc]
  obtain ⟨R,crossRight,hMR⟩ := transportEndArc p hp (hRightPath f) (hRightPath g) (-σ < 0)
    (hR ⟨v₀,hVp,hVR⟩)
  have hDE : f ≫ f = g := (compactPeriodPositiveDeck_add b p hp 2 2).symm
  have hFix (s : unitInterval) (e : Bool) :
      f (periodSquareSlice F s (if e then 1 else 0)) = periodSquareSlice F s (if e then 1 else 0) := by
    cases e
    · exact (congrArg f (hSide s).1).trans (h₀.trans (hSide s).1.symm)
    · exact (congrArg f (hSide s).2).trans (h₁.trans (hSide s).2.symm)
  have hSides (s : unitInterval) (e : Bool) :
      f (F ⟨((if e then 1 else 0),s.val),⟨by cases e <;> simp,s.property⟩⟩) =
        F ⟨((if e then 1 else 0),s.val),⟨by cases e <;> simp,s.property⟩⟩ := by
    cases e
    · exact hFix s false
    · exact hFix s true
  let E : ∀ t : Bool, NativePeriodEndArc (outgoingIntervalEdge l k t false) (outgoingIntervalEdge l k t true)
    | false => L
    | true => R
  let flip : Bool → Bool := fun _ => true
  let G (t : {t : Bool // id t = true}) : IntervalEndCrossing (M := M p hp) (d p hp)
      (compactPeriod_complexDimension b p hp)
      (outgoingIntervalEdge a c t.val (flip t.val))
      (outgoingIntervalEdge a c t.val (!(flip t.val))) (E t.val).arc := by
    obtain ⟨t,ht⟩ := t
    cases t
    · contradiction
    · exact crossRight (by linarith)
  have hG : Function.Injective (fun t => (G t).P 0) := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ _
    exact Subtype.ext (hx.trans hy.symm)
  have hMeet (t : Bool) (w : TopCat.I) (hw : (E t).arc w ∈ range a ∪ range c) :
      ∃ ht : id t = true, (E t).arc w = (G ⟨t,ht⟩).P 0 := by
    cases t
    · obtain ⟨h,_⟩ := hML w hw
      exact False.elim ((not_lt_of_ge hσ.le) h)
    · have hrange : range ar ∪ range (ar ≫ f) = range a ∪ range c := range_twoEndAxisOther a c true
      obtain ⟨_,h⟩ := hMR w (hrange.symm ▸ hw)
      exact ⟨rfl,h⟩
  let s := (E false).t.down
  let t := periodOppositeTime (E true).t.down
  have hT : t.val < 1 := by
    change 1-(E true).t.down.val < 1
    linarith only [(E true).time_pos]
  have hST : s ≤ t := by
    change (E false).t.down.val ≤ 1-(E true).t.down.val
    linarith only [(E false).time_lt_half,(E true).time_lt_half]
  have hRealC (w : TopCat.I) : π (c w) = finiteParameterPoint ((A : ℂ)+(w.down.val : ℂ)*σ) :=
    (compactPeriodDeckPoint_projection b p hp _ _ (a w)).trans (ha w)
  have hPosF (n : ℕ) (w : TopCat.I) :
      π ((periodSquareSlice F v ≫ D p hp n) w) =
        finiteParameterPoint (displacedRealInterval A σ ε (w.down.val,v₀)) :=
    (compactPeriodDeckPoint_projection b p hp _ _ (periodSquareSlice F v w)).trans
      (hProjection ⟨(w.down.val,v₀),⟨w.down.property,v.property⟩⟩)
  have hSep : Disjoint (range a ∪ range c)
      (range (affineTimePath s t ≫ k) ∪ range (affineTimePath s t ≫ l)) := by
    have h (u : TopCat.I ⟶ X p hp)
        (hu : ∀ w : TopCat.I, π (u w) = finiteParameterPoint ((A : ℂ)+(w.down.val : ℂ)*σ)) (n : ℕ) :=
      compactPeriod_displaced_middle_disjoint_real b p hp u (periodSquareSlice F v ≫ D p hp n)
        A σ ε v₀ hε hVp hu (hPosF n) s t (E false).time_pos hT hST
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨h a ha 4,h a ha 2⟩,
      disjoint_union_right.mpr ⟨h c hRealC 4,h c hRealC 2⟩⟩
  have hJoin (w : TopCat.I) (hw : f (periodSquareSlice F v w) = periodSquareSlice F v w) :
      k w = l w := (ConcreteCategory.congr_hom hDE (periodSquareSlice F v w)).symm.trans (congrArg f hw)
  have hLocal := compactPeriodCurveIntersection_of_endpoint_arcs b p hp a c l k h₀ h₁
    (hJoin 0 (hFix v false)) (hJoin 1 (hFix v true)) E id flip G hG hSep hMeet
  have hLocal' : compactPeriodCurveIntersection b p hp
      (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c h₀ h₁))
      (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) l k
        (hJoin 0 (hFix v false)) (hJoin 1 (hFix v true)))) = -(polarBoxOrientationScale : ℚ) := by
    simpa [flip] using hLocal
  intro z
  let F' : C(closedIntervalSquare,X p hp) := f.hom.comp F
  have hFix' (u : unitInterval) (e : Bool) :
      f (periodSquareSlice F' u (if e then 1 else 0)) = periodSquareSlice F' u (if e then 1 else 0) :=
    congrArg f (hFix u e)
  have hSide' (u : unitInterval) (e : Bool) :
      f (F' ⟨((if e then 1 else 0),u.val),⟨by cases e <;> simp,u.property⟩⟩) =
        F' ⟨((if e then 1 else 0),u.val),⟨by cases e <;> simp,u.property⟩⟩ :=
    congrArg f (hSides u e)
  have hChange := periodSquareSlice_deckDifference_homology F' f v hSide'
    (hFix' 0 false) (hFix' 0 true) (hFix' v false) (hFix' v true)
  have hBot' : periodSquareSlice F' 0 = a ≫ f := congrArg (· ≫ f) hBottom
  have hRight : l ≫ f = k := by change (periodSquareSlice F v ≫ f) ≫ f = k; rw [Category.assoc,hDE]
  have hIdentify (u w : TopCat.I ⟶ X p hp) (hU : u = c) (hW : w = l)
      (hU₀ : f (u 0) = u 0) (hU₁ : f (u 1) = u 1) (hW₀ : f (w 0) = w 0) (hW₁ : f (w 1) = w 1)
      (hQ : ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) u f hU₀ hU₁) =
        ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) w f hW₀ hW₁)) :
      singularHomologyPushforward (R := ℚ) f 1 z =
        ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) l k
          (hJoin 0 (hFix v false)) (hJoin 1 (hFix v true))) := by
    subst u
    subst w
    have hPush := periodEdgeDifference_pushforward (K := ℚ) a f f f rfl h₀ h₁ hU₀ hU₁
    change singularHomologyPushforward (R := ℚ) f 1 z = _ at hPush
    rw [hPush,hQ]
    exact congrArg (ChainRepresentatives.chainClass _ 1) (by
      apply Subtype.ext
      change periodEdge (R := ℚ) (l ≫ f)-periodEdge l = periodEdge k-periodEdge l
      rw [hRight])
  rw [hIdentify _ _ hBot' rfl _ _ _ _ hChange]
  exact hLocal'

#print axioms compactEisenstein_secondTranslate_diagonal_of_square

end

end MumfordUpstream.CyclicPeriodCompactCurve
