import MumfordUpstream.CyclicPeriodBranchDeckOrbit
import Mathlib.Topology.Separation.Hausdorff

/-! Over a repeated common branch value, different lifts may use
different native ramification points. These compact classes pair to zero. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open CategoryTheory Set TopologicalSpace Mumford.Cubic Mumford.CyclicPeriodField
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

private abbrev X := schemePointSpace (compactPeriodOver b p hp)
private abbrev M := (compactPeriodVariety b p hp).analyticSpace

/-- Compactly carried classes with disjoint literal path supports
pair to zero on the original curve. -/
theorem compactPeriodCurveIntersection_eq_zero_of_disjoint_ranges
    (a l : TopCat.I ⟶ X b p hp) (d e : X b p hp ⟶ X b p hp)
    (ha₀ : d (a 0) = a 0) (ha₁ : d (a 1) = a 1)
    (hl₀ : e (l 0) = l 0) (hl₁ : e (l 1) = l 1)
    (hDis : Disjoint (range a ∪ range (a ≫ d)) (range l ∪ range (l ≫ e))) :
    compactPeriodCurveIntersection b p hp
      (ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) a d ha₀ ha₁))
      (ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) l e hl₀ hl₁)) = 0 := by
  let A : Set (M b p hp) := range a ∪ range (a ≫ d)
  let B : Set (M b p hp) := range l ∪ range (l ≫ e)
  have : CompactSpace TopCat.I := inferInstanceAs (CompactSpace (ULift unitInterval))
  have hA : IsCompact A := (isCompact_range a.hom.continuous).union (isCompact_range (a ≫ d).hom.continuous)
  have hB : IsCompact B := (isCompact_range l.hom.continuous).union (isCompact_range (l ≫ e).hom.continuous)
  have hSep : SeparatedNhds A B :=
    SeparatedNhds.of_isCompact_isCompact_isClosed hA hB hB.isClosed hDis
  obtain ⟨U,V,hU,hV,hAU,hBV,hUV⟩ := hSep
  let U' : Opens (M b p hp) := ⟨U,hU⟩
  let V' : Opens (M b p hp) := ⟨V,hV⟩
  obtain ⟨ca,hca⟩ := periodEdgeDifference_in_open_image_of_both_paths (K := ℚ) (X := X b p hp)
    U' a d (fun s => hAU (Or.inl (mem_range_self s))) (fun s => hAU (Or.inr (mem_range_self s)))
    ha₀ ha₁
  obtain ⟨cl,hcl⟩ := periodEdgeDifference_in_open_image_of_both_paths (K := ℚ) (X := X b p hp)
    V' l e (fun s => hBV (Or.inl (mem_range_self s))) (fun s => hBV (Or.inr (mem_range_self s)))
    hl₀ hl₁
  have hZero := poincareIntersection_eq_zero_of_disjoint_open
    (compactPeriodVariety b p hp).complexDimension (by rw [compactPeriod_complexDimension])
    (M := M b p hp) U' V' hUV ca cl
  exact (congrArg₂ (compactPeriodCurveIntersection b p hp) hca.symm hcl.symm).trans hZero

private theorem pathRange_disjoint_of_opposite_slope
    (a l : TopCat.I ⟶ X b p hp) (i : IncidenceIndex)
    (σ η : ℝ) (hσ : 0 < σ) (hη : η < 0)
    (ha : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a t) =
      finiteParameterPoint (p i+(t.down.val : ℂ)*σ))
    (hl : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (l t) =
      finiteParameterPoint (p i+(t.down.val : ℂ)*η))
    (h₀ : a 0 ≠ l 0) : Disjoint (range a) (range l) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨u,rfl⟩ ⟨v,hv⟩
  have h := congrArg (schemeComplexPoints.map (compactPeriodProjectionOver b p hp)) hv
  rw [hl,ha] at h
  have hComplex := add_left_cancel (finiteParameterPoint_injective h)
  have hReal : v.down.val*η = u.down.val*σ := by exact_mod_cast hComplex
  have hu : u.down.val = 0 := by
    by_contra hn
    have hz := mul_nonpos_of_nonneg_of_nonpos v.down.property.1 hη.le
    have hσ₀ := mul_pos (lt_of_le_of_ne u.down.property.1 (Ne.symm hn)) hσ
    linarith only [hReal,hz,hσ₀]
  have hv₀ : v.down.val = 0 := by
    rw [hu,zero_mul] at hReal
    exact (mul_eq_zero.mp hReal).resolve_right hη.ne
  have hu' : u = 0 := ULift.ext _ _ (Subtype.ext hu)
  have hv' : v = 0 := ULift.ext _ _ (Subtype.ext hv₀)
  exact h₀ ((congrArg a hu').symm.trans (hv.symm.trans (congrArg l hv')))

/-- At opposite sides of a base branch value, the closed lifted
differences pair to zero when the two ramification points differ. -/
theorem compactPeriodCurveIntersection_adjacent_eq_zero_of_distinct_fibre
    (a l : TopCat.I ⟶ X b p hp) (d e : X b p hp ⟶ X b p hp)
    (ha₀ : d (a 0) = a 0) (ha₁ : d (a 1) = a 1)
    (hl₀ : e (l 0) = l 0) (hl₁ : e (l 1) = l 1)
    (hDeckD : ∀ x : X b p hp, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (d x) =
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) x)
    (hDeckE : ∀ x : X b p hp, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (e x) =
      schemeComplexPoints.map (compactPeriodProjectionOver b p hp) x)
    (i : IncidenceIndex) (σ η : ℝ) (hσ : 0 < σ) (hη : η < 0)
    (ha : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (a t) =
      finiteParameterPoint (p i+(t.down.val : ℂ)*σ))
    (hl : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver b p hp) (l t) =
      finiteParameterPoint (p i+(t.down.val : ℂ)*η))
    (hDistinct : a 0 ≠ l 0) :
    compactPeriodCurveIntersection b p hp
      (ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) a d ha₀ ha₁))
      (ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) l e hl₀ hl₁)) = 0 := by
  apply compactPeriodCurveIntersection_eq_zero_of_disjoint_ranges b p hp a l d e ha₀ ha₁ hl₀ hl₁
  have haD (t : TopCat.I) := (hDeckD (a t)).trans (ha t)
  have hlE (t : TopCat.I) := (hDeckE (l t)).trans (hl t)
  refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨?_,?_⟩,
    disjoint_union_right.mpr ⟨?_,?_⟩⟩
  · exact pathRange_disjoint_of_opposite_slope b p hp a l i σ η hσ hη ha hl hDistinct
  · exact pathRange_disjoint_of_opposite_slope b p hp a (l ≫ e) i σ η hσ hη ha hlE (hl₀.symm ▸ hDistinct)
  · exact pathRange_disjoint_of_opposite_slope b p hp (a ≫ d) l i σ η hσ hη haD hl (ha₀.symm ▸ hDistinct)
  · exact pathRange_disjoint_of_opposite_slope b p hp (a ≫ d) (l ≫ e) i σ η hσ hη haD hlE
      (ha₀.symm ▸ hl₀.symm ▸ hDistinct)

/-- At a double Eisenstein branch, an odd deck translate uses the
other branch disk and contributes zero to the rational pairing. -/
theorem compactEisenstein_adjacent_oddDeck_pairing_eq_zero
    (a l : TopCat.I ⟶ X .eisenstein p hp) (i : Fin 4) (σ η : ℝ) (hσ : 0 < σ) (hη : η < 0)
    (ha : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver .eisenstein p hp) (a t) =
      finiteParameterPoint (p (.inl i)+(t.down.val : ℂ)*σ))
    (hl : ∀ t : TopCat.I, schemeComplexPoints.map (compactPeriodProjectionOver .eisenstein p hp) (l t) =
      finiteParameterPoint (p (.inl i)+(t.down.val : ℂ)*η))
    (h₀ : a 0 = l 0) (n : ℕ) (hn : Odd n) :
    let d := compactPeriodPositiveDeck .eisenstein p hp 2
    let l' := l ≫ compactPeriodPositiveDeck .eisenstein p hp n
    ∀ (ha₀ : d (a 0) = a 0) (ha₁ : d (a 1) = a 1)
      (hl₀ : d (l' 0) = l' 0) (hl₁ : d (l' 1) = l' 1),
      compactPeriodCurveIntersection .eisenstein p hp
        (ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) a d ha₀ ha₁))
        (ChainRepresentatives.chainClass _ 1 (periodEdgeDifference (R := ℚ) l' d hl₀ hl₁)) = 0 := by
  intro d l' ha₀ ha₁ hl₀ hl₁
  have hL₀ : schemeComplexPoints.map (compactPeriodProjectionOver .eisenstein p hp) (l 0) =
      finiteParameterPoint (p (.inl i)) := by simpa using hl 0
  have hLift (t : TopCat.I) : schemeComplexPoints.map (compactPeriodProjectionOver .eisenstein p hp) (l' t) =
      finiteParameterPoint (p (.inl i)+(t.down.val : ℂ)*η) :=
    (compactPeriodDeckPoint_projection .eisenstein p hp _ _ (l t)).trans (hl t)
  have hd (x : X .eisenstein p hp) : schemeComplexPoints.map (compactPeriodProjectionOver .eisenstein p hp) (d x) =
      schemeComplexPoints.map (compactPeriodProjectionOver .eisenstein p hp) x :=
    compactPeriodDeckPoint_projection .eisenstein p hp _ _ x
  apply compactPeriodCurveIntersection_adjacent_eq_zero_of_distinct_fibre .eisenstein p hp a l'
    d d ha₀ ha₁ hl₀ hl₁ hd hd (.inl i) σ η hσ hη ha hLift
  intro he
  have hh : compactPeriodPositiveDeck .eisenstein p hp n (l 0) = l 0 := he.symm.trans h₀
  obtain ⟨x,hx⟩ := (compactEisenstein_doubleBranch_deck_eq_iff p hp i (l 0) hL₀ n).mp hh
  obtain ⟨y,hy⟩ := hn
  omega

#print axioms compactPeriodCurveIntersection_eq_zero_of_disjoint_ranges
#print axioms compactPeriodCurveIntersection_adjacent_eq_zero_of_distinct_fibre
#print axioms compactEisenstein_adjacent_oddDeck_pairing_eq_zero

end

end MumfordUpstream.CyclicPeriodCompactCurve
