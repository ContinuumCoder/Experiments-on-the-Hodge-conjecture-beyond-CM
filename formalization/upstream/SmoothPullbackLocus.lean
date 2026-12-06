import MumfordUpstream.OpenImmersionScalarFibre
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! Smoothness at the image of a point implies smoothness at its
specified pullback, over an arbitrary change of base. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem pullback_snd_mem_smoothLocus {X S B : Scheme.{0}} (f : X ⟶ S) (g : B ⟶ S)
    [LocallyOfFinitePresentation f] {y : ↥(pullback f g)}
    (h : pullback.fst f g y ∈ f.smoothLocus) : y ∈ (pullback.snd f g).smoothLocus := by
  let U := f.smoothLocus
  have hU : Smooth (U.ι ≫ f) := by
    apply Scheme.Hom.smoothLocus_eq_top_iff.mp
    rw [← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique (fun x _ => x.property)
  let : Smooth (U.ι ≫ f) := hU
  let P := IsPullback.of_hasPullback f g
  let j := scalarFibreOpenImmersion U.ι (pullback.fst f g) (pullback.snd f g) P
    (rfl : U.ι ≫ f = U.ι ≫ f)
  have hRange : j.opensRange = pullback.fst f g ⁻¹ᵁ U := by
    rw [scalarFibreOpenImmersion_opensRange,U.opensRange_ι]
  obtain ⟨z,hz⟩ : y ∈ Set.range j := by
    rw [← Scheme.Hom.coe_opensRange,hRange]
    exact h
  have hSmooth : Smooth (j ≫ pullback.snd f g) := by
    rw [scalarFibreOpenImmersion_toScalar]
    infer_instance
  let : Smooth (j ≫ pullback.snd f g) := hSmooth
  have hz' : z ∈ j ⁻¹ᵁ (pullback.snd f g).smoothLocus := by
    rw [Scheme.Hom.preimage_smoothLocus_eq,Scheme.Hom.smoothLocus_eq_top]
    trivial
  change j z ∈ (pullback.snd f g).smoothLocus at hz'
  exact hz ▸ hz'

#print axioms pullback_snd_mem_smoothLocus

end
end MumfordUpstream
