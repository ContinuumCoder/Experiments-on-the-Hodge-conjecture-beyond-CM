import MumfordUpstream.CubicAlgebraicDivisorOverlap

/-! # The glued compact cubic divisor and its actual affine-base pullbacks -/

namespace MumfordUpstream.CubicAlgebraicDivisorGlobal

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicDivisorOverlap
open Mumford.CubicDivisorTransition

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

local instance (j : Bool) : IsOpenImmersion (overlapToChart j) := by
  cases j
  · exact overlapToFinite_open
  · exact overlapToInfinity_open

variable (A : CubicCoefficients ℂ)

private abbrev common := chartDivisorOverlapScheme A false
private abbrev p := chartDivisorOverlapInclusion A false

def divisorOverlapToChart (j : Bool) : common A ⟶ chartDivisorScheme A j := by
  cases j
  · exact chartDivisorOverlapToChart A false
  · exact (chartDivisorOverlapIso A).hom ≫ chartDivisorOverlapToChart A true

private theorem divisorOverlapToChart_true :
    divisorOverlapToChart A true =
      (chartDivisorOverlapIso A).hom ≫ chartDivisorOverlapToChart A true := rfl

instance divisorOverlapToChart_open (j : Bool) : IsOpenImmersion (divisorOverlapToChart A j) := by
  cases j
  · exact chartDivisorOverlapToChart_open A false
  · change IsOpenImmersion ((chartDivisorOverlapIso A).hom ≫ chartDivisorOverlapToChart A true)
    infer_instance

private theorem overlap_surface_comm (j : Bool) :
    divisorOverlapToChart A j ≫ chartDivisorInclusion A j = p A ≫ overlapToChart j := by
  cases j
  · exact (chartDivisorOverlap_isPullback A false).w.symm
  · change ((chartDivisorOverlapIso A).hom ≫ chartDivisorOverlapToChart A true) ≫ chartDivisorInclusion A true = _
    rw [Category.assoc, ← (chartDivisorOverlap_isPullback A true).w, ← Category.assoc,
      chartDivisorOverlapIso_hom_inclusion]

def divisorDiagram : WidePushoutShape Bool ⥤ Scheme.{0} :=
  WidePushoutShape.wideSpan (common A) (chartDivisorScheme A) (divisorOverlapToChart A)

instance divisorDiagram_map_open {i j : WidePushoutShape Bool} (f : i ⟶ j) :
    IsOpenImmersion ((divisorDiagram A).map f) := by
  cases f with
  | id i =>
    change IsOpenImmersion (𝟙 ((divisorDiagram A).obj i))
    infer_instance
  | init j => exact divisorOverlapToChart_open A j

abbrev cubicDivisorScheme := colimit (divisorDiagram A)

def divisorChartImmersion (j : Bool) : chartDivisorScheme A j ⟶ cubicDivisorScheme A :=
  colimit.ι (divisorDiagram A) (some j)

set_option backward.isDefEq.respectTransparency false in
instance divisorChartImmersion_open (j : Bool) : IsOpenImmersion (divisorChartImmersion A j) :=
  inferInstanceAs (IsOpenImmersion ((Scheme.IsLocallyDirected.openCover (divisorDiagram A)).f (some j)))

def divisorOverlapImmersion : common A ⟶ cubicDivisorScheme A :=
  colimit.ι (divisorDiagram A) none

theorem divisorOverlap_comm (j : Bool) :
    divisorOverlapToChart A j ≫ divisorChartImmersion A j = divisorOverlapImmersion A :=
  colimit.w (divisorDiagram A) (WidePushoutShape.Hom.init j)

theorem ambientOverlap_comm (j : Bool) : overlapToChart j ≫ chartImmersion j = overlapImmersion :=
  colimit.w ambientDiagram (WidePushoutShape.Hom.init j)

private def divisorCocone : Cocone (divisorDiagram A) :=
  WidePushoutShape.mkCocone ((p A) ≫ overlapImmersion) (fun j => chartDivisorInclusion A j ≫ chartImmersion j)
    (fun j => by
      change divisorOverlapToChart A j ≫ chartDivisorInclusion A j ≫ chartImmersion j = p A ≫ overlapImmersion
      rw [← Category.assoc, overlap_surface_comm, Category.assoc, ambientOverlap_comm])

def cubicDivisorToAmbient : cubicDivisorScheme A ⟶ cubicAmbientScheme :=
  colimit.desc (divisorDiagram A) (divisorCocone A)

@[reassoc]
theorem divisorChart_comm (j : Bool) :
    divisorChartImmersion A j ≫ cubicDivisorToAmbient A = chartDivisorInclusion A j ≫ chartImmersion j :=
  colimit.ι_desc (divisorCocone A) (some j)

theorem divisorCharts_cover (x : cubicDivisorScheme A) :
    ∃ j : Bool, ∃ y : chartDivisorScheme A j, divisorChartImmersion A j y = x := by
  obtain ⟨j, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (divisorDiagram A) x
  cases j with
  | none =>
    refine ⟨false, divisorOverlapToChart A false y, ?_⟩
    exact (congrArg (fun f => f y) (divisorOverlap_comm A false)).trans hy
  | some j => exact ⟨j, y, hy⟩

private theorem schemeIso_inv_hom_apply {X Y : Scheme.{0}} (e : X ≅ Y) (y : Y) :
    e.hom (e.inv y) = y :=
  congrArg (fun t : Y ⟶ Y => t y) e.inv_hom_id

private theorem liftPointAlongIso {X Y Z : Scheme.{0}} (e : X ≅ Y) (g : Y ⟶ Z) (f : X ⟶ Z)
    (hf : f = e.hom ≫ g) (y : Y) :
    ∃ x : X, f x = g y :=
  ⟨e.inv y, (congrArg (fun t : X ⟶ Z => t (e.inv y)) hf).trans
    (congrArg (fun z : Y => g z) (schemeIso_inv_hom_apply e y))⟩

private theorem commonPointOfOverlap (j : Bool) (y : chartDivisorOverlapScheme A j) :
    ∃ v : common A, divisorOverlapToChart A j v = chartDivisorOverlapToChart A j y := by
  cases j
  · exact ⟨y, rfl⟩
  · exact liftPointAlongIso (chartDivisorOverlapIso A) (chartDivisorOverlapToChart A true)
      (divisorOverlapToChart A true) (divisorOverlapToChart_true A) y

private theorem overlapToDivisor_has_point (j : Bool) {x : chartDivisorScheme A j}
    (hx : chartDivisorInclusion A j x ∈ (overlapToChart j).opensRange) :
    ∃ y : common A, divisorOverlapToChart A j y = x := by
  let I := chartDivisorOverlapInclusion A j
  let u := chartDivisorOverlapToChart A j
  let i := chartDivisorInclusion A j
  let f := overlapToChart j
  let : IsOpenImmersion f := inferInstanceAs (IsOpenImmersion (overlapToChart j))
  have h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
    (chartDivisorOverlap_isPullback A j) (⊤ : puncturedBaseModel.Opens)
  have hr : u.opensRange = i ⁻¹ᵁ f.opensRange := by
    simpa [Scheme.Hom.image_top_eq_opensRange] using h
  have hz : x ∈ u.opensRange := hr.symm ▸ hx
  obtain ⟨y, hy⟩ := hz
  obtain ⟨v, hv⟩ := commonPointOfOverlap A j y
  exact ⟨v, hv.trans hy⟩

private theorem divisorChart_opensRange (j : Bool) :
    (divisorChartImmersion A j).opensRange =
      (cubicDivisorToAmbient A) ⁻¹ᵁ (chartImmersion j).opensRange := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    exact ⟨chartDivisorInclusion A j y, (congrArg (fun f => f y) (divisorChart_comm A j)).symm⟩
  · intro x hx
    obtain ⟨k, y, hy⟩ := divisorCharts_cover A x
    by_cases hj : k = j
    · subst k
      exact ⟨y, hy⟩
    let z := cubicDivisorToAmbient A x
    have hzy : chartImmersion k (chartDivisorInclusion A k y) = z :=
      (congrArg (fun f => f y) (divisorChart_comm A k)).symm.trans (congrArg (cubicDivisorToAmbient A) hy)
    have hz₀ : z ∈ (chartImmersion j).opensRange := hx
    have hz₁ : z ∈ (chartImmersion k).opensRange := ⟨chartDivisorInclusion A k y, hzy⟩
    have hz : z ∈ overlapImmersion.opensRange := by
      rw [overlap_opensRange]
      cases j <;> cases k
      · exact (hj rfl).elim
      · exact ⟨hz₀, hz₁⟩
      · exact ⟨hz₁, hz₀⟩
      · exact (hj rfl).elim
    obtain ⟨w, hw⟩ := hz
    have hW : overlapToChart k w = chartDivisorInclusion A k y := by
      apply (chartImmersion k).isOpenEmbedding.injective
      exact (congrArg (fun f => f w) (ambientOverlap_comm k)).trans (hw.trans hzy.symm)
    obtain ⟨v, hv⟩ := overlapToDivisor_has_point A k ⟨w, hW⟩
    refine ⟨divisorOverlapToChart A j v, ?_⟩
    exact (congrArg (fun f => f v) (divisorOverlap_comm A j)).trans
      ((congrArg (fun f => f v) (divisorOverlap_comm A k)).symm.trans
        ((congrArg (divisorChartImmersion A k) hv).trans hy))

set_option backward.isDefEq.respectTransparency false in
theorem divisorChart_isPullback (j : Bool) :
    IsPullback (divisorChartImmersion A j) (chartDivisorInclusion A j)
      (cubicDivisorToAmbient A) (chartImmersion j) := by
  let f := cubicDivisorToAmbient A
  let g := chartImmersion j
  let d := divisorChartImmersion A j
  let c := chartDivisorInclusion A j
  let W := pullback f g
  let u := pullback.fst f g
  let v := pullback.snd f g
  let l := pullback.lift d c (divisorChart_comm A j)
  have hu : l ≫ u = d := pullback.lift_fst _ _ _
  have hv : l ≫ v = c := pullback.lift_snd _ _ _
  let : IsOpenImmersion (l ≫ u) := hu.symm ▸ divisorChartImmersion_open A j
  let : IsOpenImmersion l := IsOpenImmersion.of_comp l u
  have h : l.opensRange = ⊤ := by
    apply top_unique
    intro x _
    have hcomm : u ≫ f = v ≫ g := pullback.condition
    have hF : f (u x) ∈ g.opensRange :=
      ⟨v x, (congrArg (fun t : W ⟶ cubicAmbientScheme => t x) hcomm).symm⟩
    have hD : u x ∈ d.opensRange := (divisorChart_opensRange A j).symm ▸ hF
    obtain ⟨y, hy⟩ := hD
    refine ⟨y, u.isOpenEmbedding.injective ?_⟩
    exact (congrArg (fun t => t y) hu).trans hy
  let : IsIso l := isIso_of_isOpenImmersion_of_opensRange_eq_top l h
  exact IsPullback.of_iso_pullback ⟨divisorChart_comm A j⟩ (asIso l) hu hv

instance cubicDivisorToAmbient_closed : IsClosedImmersion (cubicDivisorToAmbient A) := by
  let U (j : Bool) := (chartImmersion j).opensRange
  have hU : (⨆ j, U j) = ⊤ :=
    top_unique (baseOpens_cover ▸ sup_le (le_iSup U false) (le_iSup U true))
  apply (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion) U hU).mpr
  intro j
  let f := cubicDivisorToAmbient A
  let g := chartImmersion j
  let e := (divisorChart_isPullback A j).isoPullback
  have hS : IsClosedImmersion (pullback.snd f g) := by
    have he : pullback.snd f g = e.inv ≫ chartDivisorInclusion A j := by
      rw [← (divisorChart_isPullback A j).isoPullback_hom_snd, Iso.inv_hom_id_assoc]
    rw [he]
    infer_instance
  exact (MorphismProperty.arrow_mk_iso_iff (@IsClosedImmersion)
    (morphismRestrictOpensRange f g)).mpr hS

#print axioms cubicDivisorToAmbient
#print axioms divisorChart_isPullback
#print axioms cubicDivisorToAmbient_closed

end

end MumfordUpstream.CubicAlgebraicDivisorGlobal
