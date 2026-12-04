import MumfordUpstream.CyclicEisensteinBranchChart
import MumfordUpstream.CyclicPeriodCompactDeckAction

/-! The scalar deck action on the actual finite normalized Eisenstein chart. -/

namespace MumfordUpstream.CyclicPeriodCompactCurve

open AlgebraicGeometry CategoryTheory Polynomial Mumford.Cubic Mumford.CyclicPeriodField
open Mumford.CyclicEisensteinAffineNormalization

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable (p : IncidenceIndex → ℂ) (hp : Function.Injective p)

variable [Fact (Irreducible (coverPolynomial .eisenstein p))]

variable (ζ : ℂ) (hζ : ζ ^ CoverType.eisenstein.coverDegree = 1)

/-- The compact deck action preserves the integral closure of the finite
parameter ring. Its action in the checked two-equation presentation is
obtained by transporting this integral closure action. -/
def eisensteinAffineDeck : EisensteinAffineRing p ≃ₐ[ℂ[X]] EisensteinAffineRing p :=
  let e := eisensteinAffineIntegralClosureEquiv p hp
  e.trans (((compactPeriodDeckField .eisenstein p ζ hζ).restrictScalars ℂ[X]).mapIntegralClosure.trans e.symm)

theorem eisensteinAffineToField_deck (x : EisensteinAffineRing p) :
    eisensteinAffineToField p (eisensteinAffineDeck p hp ζ hζ x) =
      compactPeriodDeckField .eisenstein p ζ hζ (eisensteinAffineToField p x) := by
  rw [← eisensteinAffineIntegralClosureEquiv_apply_val p hp]
  change ((eisensteinAffineIntegralClosureEquiv p hp)
    ((eisensteinAffineIntegralClosureEquiv p hp).symm _) : CurveField .eisenstein p) = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

omit [Fact (Irreducible (coverPolynomial .eisenstein p))] in
private theorem fieldDeck_base (q : ℂ[X]) :
    compactPeriodDeckField .eisenstein p ζ hζ (algebraMap ℂ[X] (CurveField .eisenstein p) q) =
      algebraMap ℂ[X] (CurveField .eisenstein p) q :=
  ((compactPeriodDeckField .eisenstein p ζ hζ).restrictScalars ℂ[X]).commutes q

include hp in
private theorem affineToField_injective : Function.Injective (eisensteinAffineToField p) := by
  intro x y h
  apply (eisensteinAffineIntegralClosureEquiv p hp).injective
  apply Subtype.ext
  simpa only [eisensteinAffineIntegralClosureEquiv_apply_val] using h

theorem eisensteinAffineDeck_w :
    eisensteinAffineDeck p hp ζ hζ (chartW p) =
      algebraMap ℂ (EisensteinAffineRing p) (ζ ^ 3) * chartW p := by
  apply affineToField_injective p hp
  rw [eisensteinAffineToField_deck, eisensteinAffineToField_w, map_mul, eisensteinAffineToField_w]
  have hc : eisensteinAffineToField p (algebraMap ℂ (EisensteinAffineRing p) (ζ ^ 3)) =
      algebraMap ℂ (CurveField .eisenstein p) (ζ ^ 3) :=
    ((eisensteinAffineToField p).restrictScalars ℂ).commutes _
  rw [hc, secondaryCoordinate, map_div₀, map_pow, compactPeriodDeckField_coveringCoordinate,
    fieldDeck_base, mul_pow, ← map_pow, mul_div_assoc]

theorem eisensteinAffineDeck_y :
    eisensteinAffineDeck p hp ζ hζ (chartY p) = algebraMap ℂ (EisensteinAffineRing p) ζ * chartY p := by
  apply affineToField_injective p hp
  rw [eisensteinAffineToField_deck, eisensteinAffineToField_y, map_mul, eisensteinAffineToField_y,
    compactPeriodDeckField_coveringCoordinate]
  have hc : eisensteinAffineToField p (algebraMap ℂ (EisensteinAffineRing p) ζ) =
      algebraMap ℂ (CurveField .eisenstein p) ζ :=
    ((eisensteinAffineToField p).restrictScalars ℂ).commutes ζ
  rw [hc]

def eisensteinAffineDeckMap : Spec (.of (EisensteinAffineRing p)) ⟶ Spec (.of (EisensteinAffineRing p)) :=
  Spec.map (CommRingCat.ofHom (eisensteinAffineDeck p hp ζ hζ).toRingHom)

theorem eisensteinGeneric_comp_deckMap :
    Spec.map (CommRingCat.ofHom (eisensteinAffineToField p).toRingHom) ≫ eisensteinAffineDeckMap p hp ζ hζ =
      Spec.map (CommRingCat.ofHom (compactPeriodDeckField .eisenstein p ζ hζ).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (eisensteinAffineToField p).toRingHom) := by
  unfold eisensteinAffineDeckMap
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  apply congrArg (fun f => Spec.map (CommRingCat.ofHom f))
  apply RingHom.ext
  exact eisensteinAffineToField_deck p hp ζ hζ

/-- The actual compact deck map restricts to the normalized two-equation
chart, including all four double branch values. -/
theorem compactPeriodDeck_restricts_eisensteinAffine :
    compactEisensteinAffineOpen p hp ≫ (compactPeriodDeck .eisenstein p hp ζ hζ).hom =
      eisensteinAffineDeckMap p hp ζ hζ ≫ compactEisensteinAffineOpen p hp := by
  let C := compactPeriodCurve .eisenstein p hp
  let j := compactEisensteinAffineOpen p hp
  let η := Spec.map (CommRingCat.ofHom (eisensteinAffineToField p).toRingHom)
  let D := (compactPeriodDeck .eisenstein p hp ζ hζ).hom
  let d := eisensteinAffineDeckMap p hp ζ hζ
  let κ := compactPeriodGenericPoint .eisenstein p hp
  let a := Spec.map (CommRingCat.ofHom (compactPeriodDeckField .eisenstein p ζ hζ).toRingHom)
  have : IsOpenImmersion j := compactEisensteinAffineOpen_isOpenImmersion p hp
  have hGen : η ≫ j = κ := compactEisensteinAffineOpen_generic p hp
  have hDeck : η ≫ d = a ≫ η := eisensteinGeneric_comp_deckMap p hp ζ hζ
  have : IsDominant (η ≫ j) := by rw [hGen]; exact compactPeriodGenericPoint_isDominant .eisenstein p hp
  have : IsDominant η := IsDominant.of_comp_of_isOpenImmersion η j
  have : IsReduced (Spec (.of (EisensteinAffineRing p))) := isReduced_of_isOpenImmersion j
  have : C.IsSeparated := by
    let s := compactPeriodStructureMap .eisenstein p hp
    have : IsProper s := compactPeriodStructureMap_isProper .eisenstein p hp
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from s]
    infer_instance
  change j ≫ D = d ≫ j
  apply ext_of_isDominant η
  calc
    η ≫ (j ≫ D) = κ ≫ D := by rw [← Category.assoc, hGen]
    _ = a ≫ κ := compactPeriodDeck_generic .eisenstein p hp ζ hζ
    _ = a ≫ (η ≫ j) := by rw [hGen]
    _ = (a ≫ η) ≫ j := (Category.assoc _ _ _).symm
    _ = (η ≫ d) ≫ j := congrArg (fun v => v ≫ j) hDeck.symm
    _ = η ≫ (d ≫ j) := Category.assoc _ _ _

#print axioms eisensteinAffineDeck_y
#print axioms eisensteinAffineDeck_w
#print axioms compactPeriodDeck_restricts_eisensteinAffine

end

end MumfordUpstream.CyclicPeriodCompactCurve
