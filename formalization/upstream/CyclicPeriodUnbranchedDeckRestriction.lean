import MumfordUpstream.CyclicPeriodUnbranchedDeck
import MumfordUpstream.CyclicPeriodCompactDeckAction
import MumfordUpstream.CyclicPeriodUnbranchedScheme

/-! The canonical algebraic deck action is the explicit scalar map on
the actual étale open of the proper curve. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Polynomial Mumford.Cubic Mumford.CyclicPeriodField

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable (b : CoverType) (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

def unbranchedDeckMap (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) :
    Spec (.of (UnbranchedCoverRing b p)) ⟶ Spec (.of (UnbranchedCoverRing b p)) :=
  Spec.map (CommRingCat.ofHom (unbranchedDeck b p ζ hζ).toRingHom)

theorem unbranchedGeneric_comp_deckMap (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) :
    Spec.map (CommRingCat.ofHom (unbranchedToPeriodField b p).toRingHom) ≫ unbranchedDeckMap b p ζ hζ =
      Spec.map (CommRingCat.ofHom (compactPeriodDeckField b p ζ hζ).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (unbranchedToPeriodField b p).toRingHom) := by
  unfold unbranchedDeckMap
  rw [← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
    (congrArg AlgHom.toRingHom (unbranchedToPeriodField_deck b p ζ hζ))

/-- Pulling the deck action back to the genuine affine open gives the
scalar transformation on the same adjoined coordinate. -/
theorem compactPeriodDeck_restricts_unbranched (ζ : ℂ) (hζ : ζ^b.coverDegree = 1) :
    compactPeriodUnbranchedOpen b p hp ≫ (compactPeriodDeck b p hp ζ hζ).hom =
      unbranchedDeckMap b p ζ hζ ≫ compactPeriodUnbranchedOpen b p hp := by
  let C := compactPeriodCurve b p hp
  let j := compactPeriodUnbranchedOpen b p hp
  let η := Spec.map (CommRingCat.ofHom (unbranchedToPeriodField b p).toRingHom)
  let D := (compactPeriodDeck b p hp ζ hζ).hom
  let d := unbranchedDeckMap b p ζ hζ
  let κ := compactPeriodGenericPoint b p hp
  let a := Spec.map (CommRingCat.ofHom (compactPeriodDeckField b p ζ hζ).toRingHom)
  have hj : IsOpenImmersion j := compactPeriodUnbranchedOpen_isOpenImmersion b p hp
  have hGen : η ≫ j = κ := unbranchedGeneric_comp_open b p hp
  have : IsDominant (η ≫ j) := by rw [hGen]; exact compactPeriodGenericPoint_isDominant b p hp
  have : IsDominant η := IsDominant.of_comp_of_isOpenImmersion η j
  have : IsReduced (Spec (.of (UnbranchedCoverRing b p))) := isReduced_of_isOpenImmersion j
  have : C.IsSeparated := by
    let s := compactPeriodStructureMap b p hp
    have : IsProper s := compactPeriodStructureMap_isProper b p hp
    rw [Scheme.isSeparated_iff,← Limits.terminal.comp_from s]
    infer_instance
  change j ≫ D = d ≫ j
  apply ext_of_isDominant η
  calc
    η ≫ (j ≫ D) = κ ≫ D := by rw [← Category.assoc,hGen]
    _ = a ≫ κ := compactPeriodDeck_generic b p hp ζ hζ
    _ = a ≫ (η ≫ j) := by rw [hGen]
    _ = (η ≫ d) ≫ j := by rw [← Category.assoc,unbranchedGeneric_comp_deckMap b p ζ hζ]
    _ = η ≫ (d ≫ j) := Category.assoc _ _ _

#print axioms compactPeriodDeck_restricts_unbranched

end

end MumfordUpstream.CyclicPeriodCompactCurve
