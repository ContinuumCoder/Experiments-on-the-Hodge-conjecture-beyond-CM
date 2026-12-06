import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! The fibre of an open subscheme is the corresponding open of the fibre. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {U X S B Y : Scheme.{0}} {s : X ⟶ S} {p : B ⟶ S}
  (j : U ⟶ X) [IsOpenImmersion j] (g : Y ⟶ X) (v : Y ⟶ B) (P : IsPullback g v s p)
  {u : U ⟶ S} (h : j ≫ s = u)

/-- The specified cartesian model receives the fibrewise open immersion. -/
def scalarFibreOpenImmersion : pullback u p ⟶ Y :=
  P.lift (pullback.fst u p ≫ j) (pullback.snd u p)
    (by rw [Category.assoc,h]; exact pullback.condition)

theorem scalarFibreOpenImmersion_toOriginal :
    scalarFibreOpenImmersion j g v P h ≫ g = pullback.fst u p ≫ j :=
  P.lift_fst _ _ _

theorem scalarFibreOpenImmersion_toScalar :
    scalarFibreOpenImmersion j g v P h ≫ v = pullback.snd u p :=
  P.lift_snd _ _ _

theorem scalarFibreOpenImmersion_isPullback :
    IsPullback (scalarFibreOpenImmersion j g v P h) (pullback.fst u p) g j := by
  have hOuter : IsPullback (scalarFibreOpenImmersion j g v P h ≫ v) (pullback.fst u p) p u := by
    rw [scalarFibreOpenImmersion_toScalar]
    exact (IsPullback.of_hasPullback u p).flip
  have hOuter' : IsPullback (scalarFibreOpenImmersion j g v P h ≫ v) (pullback.fst u p) p (j ≫ s) := h.symm ▸ hOuter
  exact hOuter'.of_right (scalarFibreOpenImmersion_toOriginal j g v P h) P.flip

instance : IsOpenImmersion (scalarFibreOpenImmersion j g v P h) :=
  MorphismProperty.of_isPullback (scalarFibreOpenImmersion_isPullback j g v P h).flip inferInstance

theorem scalarFibreOpenImmersion_opensRange :
    (scalarFibreOpenImmersion j g v P h).opensRange = g ⁻¹ᵁ j.opensRange := by
  have h' := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
    (scalarFibreOpenImmersion_isPullback j g v P h).flip (⊤ : U.Opens)
  simpa only [Scheme.Hom.preimage_top,Scheme.Hom.image_top_eq_opensRange] using h'

#print axioms scalarFibreOpenImmersion_isPullback
#print axioms scalarFibreOpenImmersion_opensRange

end
end MumfordUpstream
