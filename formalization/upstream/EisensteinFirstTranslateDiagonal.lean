import MumfordUpstream.CyclicPeriodEndpointArcPairing
import MumfordUpstream.CyclicPeriodIntervalOrbitSupport
import MumfordUpstream.CyclicPeriodIsolatedEndpointArc
import MumfordUpstream.CyclicPeriodNeighborRayPlacement

/-! The first translate of a native Eisenstein deck-square interval
crosses once at a simple end and misses a double end. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Metric Set Topology Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev b := CoverType.eisenstein
private abbrev V := compactPeriodVariety b p hp
private abbrev X := schemePointSpace (compactPeriodOver b p hp)
private abbrev M := (V p hp).analyticSpace
private abbrev d := (V p hp).complexDimension
private abbrev D := compactPeriodPositiveDeck b p hp

local instance eisensteinFirstTranslatePointsT2 : T2Space (schemeComplexPoints (compactPeriodOver b p hp)) :=
  compactPeriodPoints_t2Space b p hp

def eisensteinBranchSimple : IncidenceIndex → Bool
  | .inl _ => false
  | .inr _ => true

private theorem eisDeck_zero : D p hp 0 = 𝟙 (X p hp) := by
  let i : IncidenceIndex := .inl 0
  have h := compactPeriodPositiveDeck_of_local b p hp i 0
  rw [mul_zero,stabilizerDeck_zero] at h
  exact h

private theorem eisDeck_six : D p hp 6 = 𝟙 (X p hp) :=
  (compactPeriodPositiveDeck_mod b p hp 6).trans (eisDeck_zero p hp)

theorem eisensteinDeck_two_fixes_branch (i : IncidenceIndex) (x : X p hp)
    (hx : schemeComplexPoints.map (compactPeriodProjectionOver b p hp) x = finiteParameterPoint (p i)) :
    D p hp 2 x = x :=
  (compactPeriodPositiveDeckPower_fixes_branch_iff b p hp i x hx 2).mpr
    (by cases i <;> norm_num [branchExponent,CoverType.firstExponent,b])

private theorem nativeEndpointAlternative (i : IncidenceIndex) (a : TopCat.I ⟶ X p hp)
    (σ : ℝ) (hσ : σ ≠ 0) (ha : ∀ t : TopCat.I,
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a t) =
        finiteParameterPoint (p i+(t.down.val : ℂ)*σ)) :
    ∃ (A : NativePeriodEndArc (a ≫ D p hp 1) (a ≫ D p hp 3))
      (G : eisensteinBranchSimple i = true →
        IntervalEndCrossing (M := M p hp) (d p hp) (compactPeriod_complexDimension b p hp)
          (a ≫ D p hp 2) a A.arc),
      (∀ h, (G h).P 0 = (a ≫ D p hp 2) A.t) ∧
      (∀ w : TopCat.I, A.arc w ∈ range a ∪ range (a ≫ D p hp 2) →
        ∃ h : eisensteinBranchSimple i = true, A.arc w = (G h).P 0) := by
  let D₀ := D p hp
  let π := schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
  have ha₀ : π (a 0) = finiteParameterPoint (p i) := by simpa using ha 0
  have hD (n k : ℕ) : D₀ (n+k) = D₀ n ≫ D₀ k := compactPeriodPositiveDeck_add b p hp n k
  have hP (n : ℕ) (t : TopCat.I) : π ((a ≫ D₀ n) t) =
      finiteParameterPoint (p i+(t.down.val : ℂ)*σ) :=
    (compactPeriodDeckPoint_projection b p hp _ _ (a t)).trans (ha t)
  let c := a ≫ D₀ 2
  cases i with
  | inr i =>
    let j : IncidenceIndex := .inr i
    let e := stabilizerDeck b p hp j
    have hRam : ramificationIndex b j = 6 := by norm_num [j,b,ramificationIndex,branchExponent,CoverType.coverDegree]
    have hE (n : ℕ) : e n = D₀ n := by
      have h := (compactPeriodPositiveDeck_of_local b p hp j n).symm
      change e n = D₀ (1*n) at h
      rwa [one_mul] at h
    have h6 : D₀ 6 = 𝟙 (X p hp) := eisDeck_six p hp
    have h7 : D₀ 7 = D₀ 1 := compactPeriodPositiveDeck_mod b p hp 7
    have hA : c ≫ e 4 = a := by
      change (a ≫ D₀ 2) ≫ e 4 = a
      rw [Category.assoc,hE,← hD 2 4,h6,Category.comp_id]
    have hL : c ≫ e 5 = a ≫ D₀ 1 := by
      change (a ≫ D₀ 2) ≫ e 5 = a ≫ D₀ 1
      rw [Category.assoc,hE,← hD 2 5,h7]
    have hK : c ≫ e 1 = a ≫ D₀ 3 := by
      change (a ≫ D₀ 2) ≫ e 1 = a ≫ D₀ 3
      rw [Category.assoc,hE,← hD 2 1]
    let θ := -(Real.pi/3)
    let ψ := Real.pi/3
    let φ := -(2*Real.pi/3)
    have hθ : θ < 0 := by dsimp [θ]; linarith [Real.pi_pos]
    have hψ : 0 < ψ := by dsimp [ψ]; linarith [Real.pi_pos]
    have hθπ : -Real.pi < θ := by dsimp [θ]; linarith [Real.pi_pos]
    have hψπ : ψ < Real.pi := by dsimp [ψ]; linarith [Real.pi_pos]
    have hφπ : -Real.pi < φ ∧ φ ≤ Real.pi := by dsimp [φ]; constructor <;> linarith [Real.pi_pos]
    have hφ : φ ∉ Icc θ ψ := by
      intro h
      have hh := h.1
      dsimp [θ,φ] at hh
      linarith [Real.pi_pos]
    obtain ⟨r,hr,u,t,g,l,k,ht,ht',hCutL,hCutK,hStart,hArcL,hArcK,G,hPoint,hMeet⟩ :=
      exists_compactPeriodIntervalEndArc b p hp j 4 5 1 (by decide) (by rw [hRam]; decide)
        θ ψ φ hθ hψ hθπ hψπ hφπ hφ
        (fun k ρ => by rw [hRam]; exact eisenstein_simple_diagonal_firstTranslate_rays k ρ)
        c σ hσ (hP 2)
    let U : TopCat.of (ball (0 : ℂ) r) ⟶ X p hp := TopCat.ofHom u
    let A : NativePeriodEndArc (a ≫ D₀ 1) (a ≫ D₀ 3) :=
      ⟨r,hr,u,t,ht,ht',g,l,k,hL ▸ hCutL,hK ▸ hCutK,hStart,hArcL,hArcK⟩
    have hChange (v w : TopCat.I ⟶ X p hp) (he : v = w)
        (B : IntervalEndCrossing (M := M p hp) (d p hp) (compactPeriod_complexDimension b p hp) c v A.arc) :
        ∃ B' : IntervalEndCrossing (M := M p hp) (d p hp) (compactPeriod_complexDimension b p hp) c w A.arc,
          B'.P = B.P := by
      subst w
      exact ⟨B,rfl⟩
    obtain ⟨G',hG⟩ := hChange _ _ hA G
    refine ⟨A,fun _ => G',fun _ => (congrArg (fun f => f 0) hG).trans hPoint,?_⟩
    intro w hw
    have hIn : A.arc w ∈ range c ∪ range (c ≫ e 4) := by rw [hA,union_comm]; exact hw
    exact ⟨rfl,(hMeet w hIn).trans (congrArg (fun f => f 0) hG).symm⟩
  | inl i =>
    let j : IncidenceIndex := .inl i
    let l := a ≫ D₀ 1
    let e := stabilizerDeck b p hp j
    have hL : l ≫ e 1 = a ≫ D₀ 3 := by
      have hE : e 1 = D₀ 2 := (compactPeriodPositiveDeck_of_local b p hp j 1).symm
      change (a ≫ D₀ 1) ≫ e 1 = a ≫ D₀ 3
      rw [Category.assoc,hE,← hD 1 2]
    let S : Set (X p hp) := range a ∪ range c
    have : CompactSpace TopCat.I := inferInstanceAs (CompactSpace (ULift unitInterval))
    letI : T2Space (X p hp) := compactPeriodPoints_t2Space b p hp
    have hS : IsClosed S := ((isCompact_range a.hom.continuous).union
      (isCompact_range c.hom.continuous)).isClosed
    have h₀ : l 0 ≠ a 0 := fun h => by
      obtain ⟨v,hv⟩ := (compactEisenstein_doubleBranch_deck_eq_iff p hp i (a 0) ha₀ 1).mp h
      omega
    have hc₀ : c 0 = a 0 := eisensteinDeck_two_fixes_branch p hp j (a 0) ha₀
    have hπl : π (l 0) = finiteParameterPoint (p j) := by simpa [l,j] using hP 1 0
    have hTimes (f : TopCat.I ⟶ X p hp) (hf : ∀ t : TopCat.I,
        π (f t) = finiteParameterPoint (p j+(t.down.val : ℂ)*σ))
        (t : TopCat.I) (he : f t = l 0) : t = 0 := by
      have ht := finiteParameterPoint_injective ((hf t).symm.trans ((congrArg π he).trans hπl))
      have hm : (t.down.val : ℂ)*σ = 0 := add_left_cancel (ht.trans (add_zero _).symm)
      have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
      exact ULift.ext _ _ (Subtype.ext (Complex.ofReal_injective ((mul_eq_zero.mp hm).resolve_right hσC)))
    have hAvoid : l 0 ∉ S := by
      rintro (⟨t,ht⟩ | ⟨t,ht⟩)
      · exact h₀ (ht.symm.trans (congrArg a (hTimes a ha t ht)))
      · exact h₀ (ht.symm.trans ((congrArg c (hTimes c (hP 2) t ht)).trans hc₀))
    obtain ⟨r,hr,u,t,g,l₀,k₀,ht,ht',hCutL,hCutK,hStart,hArcL,hArcK,hMeet⟩ :=
      exists_compactPeriodIntervalEndArc_avoiding_closed b p hp j 1 l σ hσ (hP 1) S hS hAvoid
    let A : NativePeriodEndArc (a ≫ D₀ 1) (a ≫ D₀ 3) :=
      ⟨r,hr,u,t,ht,ht',g,l₀,k₀,hCutL,hL ▸ hCutK,hStart,hArcL,hArcK⟩
    exact ⟨A,fun h => Bool.noConfusion h,fun h => Bool.noConfusion h,
      fun w hw => False.elim (hMeet w hw)⟩

theorem compactEisenstein_firstTranslate_diagonal
    (i j : IncidenceIndex) (a : TopCat.I ⟶ X p hp) (σ : ℝ) (hσ : σ ≠ 0)
    (hJ : p i+(σ : ℂ) = p j)
    (ha : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a t) =
      finiteParameterPoint (p i+(t.down.val : ℂ)*σ))
    (hFree : ∀ t ∈ Ioo (0 : ℝ) 1, p i+(t : ℂ)*σ ∉ range p) :
    let c := a ≫ D p hp 2
    let l := a ≫ D p hp 1
    let k := a ≫ D p hp 3
    ∀ (h₀ : c 0 = a 0) (h₁ : c 1 = a 1) (k₀ : k 0 = l 0) (k₁ : k 1 = l 1),
      compactPeriodCurveIntersection b p hp
        (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) a c h₀ h₁))
        (ChainRepresentatives.chainClass _ 1 (periodPathsDifference (R := ℚ) l k k₀ k₁)) =
      - (if eisensteinBranchSimple i then (polarBoxOrientationScale : ℚ) else 0) -
        (if eisensteinBranchSimple j then (polarBoxOrientationScale : ℚ) else 0) := by
  intro c l k h₀ h₁ k₀ k₁
  let ar := affineTimePath 1 0 ≫ a
  let π := schemeComplexPoints.map (compactPeriodProjectionOver b p hp)
  have ha' (t : TopCat.I) : π (a t) = finiteParameterPoint (p i+(t.down.val : ℂ)*σ) := ha t
  have har (t : TopCat.I) : π (ar t) = finiteParameterPoint (p j+(t.down.val : ℂ)*(-σ : ℝ)) := by
    change π (a (affineTimePath 1 0 t)) = _
    rw [ha',periodReverseTime_value,← hJ]
    congr 1
    push_cast
    ring
  obtain ⟨L,crossLeft,hCL,hML⟩ := nativeEndpointAlternative p hp i a σ hσ ha
  obtain ⟨R,crossRight,hCR,hMR⟩ := nativeEndpointAlternative p hp j ar (-σ) (neg_ne_zero.mpr hσ) har
  let A : ∀ e : Bool, NativePeriodEndArc (outgoingIntervalEdge l k e false) (outgoingIntervalEdge l k e true)
    | false => L
    | true => R
  let active : Bool → Bool
    | false => eisensteinBranchSimple i
    | true => eisensteinBranchSimple j
  let flip : Bool → Bool := fun _ => true
  let G (e : {e : Bool // active e = true}) : IntervalEndCrossing (M := M p hp) (d p hp)
      (compactPeriod_complexDimension b p hp)
      (outgoingIntervalEdge a c e.val (flip e.val)) (outgoingIntervalEdge a c e.val (!(flip e.val))) (A e.val).arc := by
    obtain ⟨q,hq⟩ := e
    cases q
    · exact crossLeft hq
    · exact crossRight hq
  have hCenters : Function.Injective (fun e => (G e).P 0) := by
    rintro ⟨e,he⟩ ⟨f,hf⟩ hP
    have hNo (he' : active false = true) (hf' : active true = true) :
        (G ⟨false,he'⟩).P 0 ≠ (G ⟨true,hf'⟩).P 0 := by
      intro h
      have hU := hCL he'
      have hV := hCR hf'
      have hVal : c L.t = c (affineTimePath 1 0 R.t) := hU.symm.trans (h.trans hV)
      have hc (t : TopCat.I) : π (c t) = finiteParameterPoint (p i+(t.down.val : ℂ)*σ) :=
        (compactPeriodDeckPoint_projection b p hp _ _ (a t)).trans (ha t)
      have h := congrArg π hVal
      rw [hc,hc,periodReverseTime_value] at h
      have hσC : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ
      have ht := Complex.ofReal_injective (mul_right_cancel₀ hσC
        (add_left_cancel (finiteParameterPoint_injective h)))
      linarith only [L.time_lt_half,R.time_lt_half,ht]
    cases e <;> cases f
    · rfl
    · exact False.elim (hNo he hf hP)
    · exact False.elim (hNo hf he hP.symm)
    · rfl
  have hMeet (e : Bool) (w : TopCat.I) (hw : (A e).arc w ∈ range a ∪ range c) :
      ∃ h : active e = true, (A e).arc w = (G ⟨e,h⟩).P 0 := by
    cases e
    · exact hML w hw
    · have hRange : range ar ∪ range (ar ≫ D p hp 2) = range a ∪ range c :=
        range_twoEndAxisOther a c true
      exact hMR w (hRange.symm ▸ hw)
  let s := (A false).t.down
  let t := periodOppositeTime (A true).t.down
  have hST : s ≤ t := by
    change (A false).t.down.val ≤ 1-(A true).t.down.val
    linarith only [(A false).time_lt_half,(A true).time_lt_half]
  have ht : t.val < 1 := by
    change 1-(A true).t.down.val < 1
    linarith only [(A true).time_pos]
  have hSep : Disjoint (range a ∪ range c)
      (range (affineTimePath s t ≫ k) ∪ range (affineTimePath s t ≫ l)) := by
    have h (m n : ℕ) (hm : m < 6) (hn : n < 6) (he : m ≠ n) :=
      compactPeriodIntervalOrbit_disjoint_interior b p hp a (p i) σ hσ ha hFree m n hm hn he
        s t (A false).time_pos ht hST
    apply disjoint_union_left.mpr
    constructor <;> apply disjoint_union_right.mpr
    · exact ⟨by simpa only [D,eisDeck_zero,Category.comp_id] using h 0 3 (by decide) (by decide) (by decide),
        by simpa only [D,eisDeck_zero,Category.comp_id] using h 0 1 (by decide) (by decide) (by decide)⟩
    · exact ⟨h 2 3 (by decide) (by decide) (by decide),h 2 1 (by decide) (by decide) (by decide)⟩
  have h := compactPeriodCurveIntersection_of_endpoint_arcs b p hp a c l k h₀ h₁ k₀ k₁
    A active flip G hCenters hSep hMeet
  dsimp only [active,flip] at h
  rw [h]
  have hsign (x y : Bool) (s : ℚ) :
      ((if x = true then if false = true then s else -s else 0) -
          if y = true then if true = true then s else -s else 0) =
        -(if x then s else 0)-(if y then s else 0) := by cases x <;> cases y <;> simp
  exact hsign _ _ _

#print axioms compactEisenstein_firstTranslate_diagonal

end

end MumfordUpstream.CyclicPeriodCompactCurve
