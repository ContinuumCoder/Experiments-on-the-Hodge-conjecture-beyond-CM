import MumfordUpstream.StratifiedMarkedProductChart
import OAI.AlgebraicTopology.Cohomology.Singular.Homotopy

/-! A fibrewise action is conjugate on Betti cohomology along a marked
product, using an actual homotopy of the transported maps. -/

namespace MumfordUpstream.StratifiedProductFiber

open CategoryTheory TopologicalSpace
open Mumford.FiberBettiStalk
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

variable {X S : TopCat.{0}} {f : X ⟶ S} {R : Set X} {s : S} {V : Opens S}
  (C : StratifiedProductChart f R s V) (d : X ⟶ X) (hd : ∀ x, f (d x) = f x)

/-- The restriction of the given fibrewise map to its actual fibre. -/
def fibreAction (t : S) : TopCat.of (fiberSpace f t) ⟶ TopCat.of (fiberSpace f t) :=
  TopCat.ofHom ⟨fun x => ⟨d x.val,(hd x.val).trans x.property⟩,
    (d.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

private def productAction (z : V × fiberSpace f s) : fiberSpace f s :=
  (C.homeomorph.symm ⟨d (C.homeomorph z).val, by
    change f (d (C.homeomorph z).val) ∈ V
    rw [hd]
    exact (C.homeomorph z).property⟩).2

private theorem continuous_productAction : Continuous (productAction C d hd) := by
  let g (z : V × fiberSpace f s) : ↥(f ⁻¹' (V : Set S)) :=
    ⟨d (C.homeomorph z).val, by
      change f (d (C.homeomorph z).val) ∈ V
      rw [hd]
      exact (C.homeomorph z).property⟩
  have hg : Continuous g :=
    (d.hom.continuous.comp (continuous_subtype_val.comp C.homeomorph.continuous)).subtype_mk _
  exact continuous_snd.comp (C.homeomorph.symm.continuous.comp hg)

private abbrev fibreIso (t : V) : TopCat.of (fiberSpace f s) ≅ TopCat.of (fiberSpace f t.val) :=
  TopCat.isoOfHomeo (X := TopCat.of (fiberSpace f s)) (Y := TopCat.of (fiberSpace f t.val))
    (C.fibreHomeomorph t.property)

/-- The fibre action pulled back to the base fibre by the literal product homeomorphism. -/
abbrev conjugateFibreAction (t : V) : TopCat.of (fiberSpace f s) ⟶ TopCat.of (fiberSpace f s) :=
  (fibreIso C t).hom ≫ fibreAction d hd t.val ≫ (fibreIso C t).inv

private theorem conjugateFibreAction_apply (t : V) (x : fiberSpace f s) :
    conjugateFibreAction C d hd t x = productAction C d hd (t,x) := rfl

/-- Even when the product chart itself does not commute with the action,
its transports induce the same Betti operator along a base path. -/
theorem conjugateFibreAction_betti_eq
    {t₀ t₁ : V} (p : Path t₀ t₁) (n : ℕ) :
    Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) (conjugateFibreAction C d hd t₀) n =
    Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ) (conjugateFibreAction C d hd t₁) n := by
  let H : TopCat.Homotopy (conjugateFibreAction C d hd t₀) (conjugateFibreAction C d hd t₁) :=
    ⟨⟨fun tx : unitInterval × fiberSpace f s => productAction C d hd (p tx.1,tx.2),
      (continuous_productAction C d hd).comp
        ((p.continuous.comp continuous_fst).prodMk continuous_snd)⟩,
      fun x => by
        change productAction C d hd (p 0,x) = _
        rw [p.source,conjugateFibreAction_apply],
      fun x => by
        change productAction C d hd (p 1,x) = _
        rw [p.target,conjugateFibreAction_apply]⟩
  exact Homotopy.singularCohomologyPullback_eq (ModuleCat.of ℚ ℚ) H n

#print axioms conjugateFibreAction_betti_eq

end
end MumfordUpstream.StratifiedProductFiber
