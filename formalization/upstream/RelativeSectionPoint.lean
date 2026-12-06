import MumfordUpstream.CubicRelativeCorrectedAmbient
import MumfordUpstream.CubicComplexAmbientFibre
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! A geometric point in a marked section is that section evaluated at its base point. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

variable {R : Type} [CommRing R] [Algebra ℂ R]

theorem cubicRelativeSection_closed [Nontrivial R] (p : Fin 5 → R) : IsClosedImmersion (cubicRelativeSection p) := by
  have h := cubicRelativeSection_over p
  let : IsClosedImmersion (cubicRelativeSection p ≫ cubicRelativeAmbientProjection R) := h.symm ▸ inferInstance
  exact IsClosedImmersion.of_comp _ (cubicRelativeAmbientProjection R)

private theorem geometricPoint_lifts_to_closed {K : Type} [Field K] {Y X : Scheme.{0}}
    (f : Y ⟶ X) [IsClosedImmersion f] (w : Spec (.of K) ⟶ X)
    (hw : w (IsLocalRing.closedPoint K) ∈ Set.range f) : ∃ u : Spec (.of K) ⟶ Y, u ≫ f = w := by
  let a := pullback.fst w f
  have hr : Set.range a = Set.univ := by
    change Set.range (pullback.fst w f) = _
    rw [Scheme.Pullback.range_fst]
    apply Set.eq_univ_of_forall
    intro z
    rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]
    exact hw
  let : Surjective a := ⟨fun z => by
    change z ∈ Set.range a
    rw [hr]
    exact Set.mem_univ z⟩
  let : IsClosedImmersion a := inferInstanceAs (IsClosedImmersion (pullback.fst w f))
  let : IsReduced (Spec (.of K)) := inferInstance
  let : IsIso a := isIso_of_isClosedImmersion_of_surjective a
  refine ⟨inv a ≫ pullback.snd w f,?_⟩
  rw [Category.assoc,← pullback.condition,← Category.assoc]
  exact IsIso.inv_hom_id_assoc (f := a) w

theorem cubicRelativeSection_point [Nontrivial R] (p : Fin 5 → R) (w : Spec (.of ℂ) ⟶ cubicRelativeAmbient R)
    (h : w (IsLocalRing.closedPoint ℂ) ∈ Set.range (cubicRelativeSection p)) :
    w = (w ≫ cubicRelativeAmbientProjection R) ≫ cubicRelativeSection p := by
  let : IsClosedImmersion (cubicRelativeSection p) := cubicRelativeSection_closed p
  obtain ⟨u,hu⟩ := geometricPoint_lifts_to_closed (cubicRelativeSection p) w h
  rw [← hu,Category.assoc u, cubicRelativeSection_over,Category.comp_id]

private abbrev P := RelativeNewtonCoordinates R

theorem cubicRelativeCorrectedModification_outside_carrier [Nontrivial R]
    (e : Fin 2 → P (R := R) ≃ₐ[R] P (R := R)) (p : Fin 2 → Fin 5 → R)
    (he : ∀ j, (eval 0).comp (e j).toRingHom = eval (p j))
    (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2) :
    ((cubicRelativeCorrectedModification e p he D hD).outside : Set (cubicRelativeAmbient R)) =
      (Set.range (cubicRelativeSection (p 0)) ∪ Set.range (cubicRelativeSection (p 1)))ᶜ := rfl

#print axioms cubicRelativeSection_point
#print axioms cubicRelativeCorrectedModification_outside_carrier

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
