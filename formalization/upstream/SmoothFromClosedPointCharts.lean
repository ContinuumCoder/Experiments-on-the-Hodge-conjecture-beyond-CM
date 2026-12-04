import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.EtaleSmooth

/-! Smoothness of a finite-type scheme over an algebraically closed
field can be checked on the points rational over the base field. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.EtaleSmooth.EtaleSmoothLocus

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem smooth_of_closedPoint_smoothLocus {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of K)) [LocallyOfFinitePresentation f]
    (h : ∀ (p : Spec (.of K) ⟶ X), p ≫ f = 𝟙 _ →
      p (IsLocalRing.closedPoint K) ∈ f.smoothLocus) :
    Smooth f := by
  let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  apply Scheme.Hom.smoothLocus_eq_top_iff.mp
  apply top_le_iff.mp
  intro x _
  by_contra hx
  let Z : Set X := (f.smoothLocus : Set X)ᶜ
  have hZ : IsClosed Z := f.smoothLocus.isOpen.isClosed_compl
  obtain ⟨y, hy, hyClosed⟩ := nonempty_inter_closedPoints (Z := Z) ⟨x, hx⟩ hZ.isLocallyClosed
  let p := pointOfClosedPoint f y hyClosed
  have hs := h p (pointOfClosedPoint_comp f y hyClosed)
  rw [show p (IsLocalRing.closedPoint K) = y from pointOfClosedPoint_apply f y hyClosed _] at hs
  exact hy hs

/-- A pointed étale source chart can supply the smoothness check at
each rational point of the target. -/
theorem smooth_of_closedPoint_etaleCharts {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of K)) [LocallyOfFinitePresentation f]
    (h : ∀ (p : Spec (.of K) ⟶ X), p ≫ f = 𝟙 _ →
      ∃ (T : Scheme.{0}) (q : T ⟶ X) (t : T),
        Etale q ∧ Smooth (q ≫ f) ∧ q t = p (IsLocalRing.closedPoint K)) :
    Smooth f := by
  apply smooth_of_closedPoint_smoothLocus f
  intro p hp
  obtain ⟨T, q, t, hq, hSmooth, ht⟩ := h p hp
  let : Etale q := hq
  let : Smooth (q ≫ f) := hSmooth
  rw [← ht]
  exact image_mem_smoothLocus q f t

#print axioms smooth_of_closedPoint_smoothLocus
#print axioms smooth_of_closedPoint_etaleCharts

end

end MumfordUpstream
