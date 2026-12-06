import MumfordUpstream.SmoothFromClosedPointCharts
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Relative smoothness over an algebraic parameter space can be checked at the closed points of the total space. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open OAI.AlgebraicGeometry.AbelianModuli.ReferenceFamily.EtaleSmooth.EtaleSmoothLocus

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

/-- If the total space is locally of finite type over an algebraically
closed field, its relative nonsmooth locus is detected by rational points. -/
theorem relativeSmooth_of_closedPoint_smoothLocus {K : Type} [Field K] [IsAlgClosed K] {X S : Scheme.{0}}
    (f : X ⟶ S) (s : S ⟶ Spec (.of K))
    [LocallyOfFinitePresentation f] [LocallyOfFiniteType (f ≫ s)]
    (h : ∀ (p : Spec (.of K) ⟶ X), p ≫ (f ≫ s) = 𝟙 _ →
      p (IsLocalRing.closedPoint K) ∈ f.smoothLocus) : Smooth f := by
  let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (f ≫ s)
  apply Scheme.Hom.smoothLocus_eq_top_iff.mp
  apply top_le_iff.mp
  intro x _
  by_contra hx
  let Z : Set X := (f.smoothLocus : Set X)ᶜ
  have hZ : IsClosed Z := f.smoothLocus.isOpen.isClosed_compl
  obtain ⟨y,hy,hyClosed⟩ := nonempty_inter_closedPoints (Z := Z) ⟨x,hx⟩ hZ.isLocallyClosed
  let p := pointOfClosedPoint (f ≫ s) y hyClosed
  have hY := h p (pointOfClosedPoint_comp (f ≫ s) y hyClosed)
  rw [show p (IsLocalRing.closedPoint K) = y from pointOfClosedPoint_apply (f ≫ s) y hyClosed _] at hY
  exact hy hY

/-- Pointed relative étale charts suffice for the same closed-point test. -/
theorem relativeSmooth_of_closedPoint_etaleCharts {K : Type} [Field K] [IsAlgClosed K] {X S : Scheme.{0}}
    [IsAffine S] [IsLocallyNoetherian S]
    (f : X ⟶ S) (s : S ⟶ Spec (.of K))
    [LocallyOfFinitePresentation f] [LocallyOfFiniteType (f ≫ s)]
    (h : ∀ (p : Spec (.of K) ⟶ X), p ≫ (f ≫ s) = 𝟙 _ →
      ∃ (T : Scheme.{0}) (q : T ⟶ X) (t : T), Etale q ∧ Smooth (q ≫ f) ∧ q t = p (IsLocalRing.closedPoint K)) :
    Smooth f := by
  apply relativeSmooth_of_closedPoint_smoothLocus f s
  intro p hp
  obtain ⟨T,q,t,hq,hSmooth,ht⟩ := h p hp
  let : Etale q := hq
  let : Smooth (q ≫ f) := hSmooth
  rw [← ht]
  exact image_mem_smoothLocus q f t

#print axioms relativeSmooth_of_closedPoint_etaleCharts

/-- For a chosen geometric fibre, checking the relative smooth locus at
its rational points suffices even if other fibres have singularities. -/
theorem fibre_mem_relativeSmoothLocus_of_closedPoints {K : Type} [Field K] [IsAlgClosed K] {X S : Scheme.{0}}
    (f : X ⟶ S) (s : Spec (.of K) ⟶ S) [LocallyOfFinitePresentation f]
    (h : ∀ (p : Spec (.of K) ⟶ X), p ≫ f = s → p (IsLocalRing.closedPoint K) ∈ f.smoothLocus)
    (x : X) (hx : f x = s (IsLocalRing.closedPoint K)) : x ∈ f.smoothLocus := by
  let Y := pullback f s
  let a : Y ⟶ X := pullback.fst f s
  let b : Y ⟶ Spec (.of K) := pullback.snd f s
  let : LocallyOfFiniteType b := inferInstanceAs (LocallyOfFiniteType (pullback.snd f s))
  let : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace b
  by_contra hn
  have ha : x ∈ Set.range a := by
    change x ∈ Set.range (pullback.fst f s)
    rw [Scheme.Pullback.range_fst]
    exact ⟨IsLocalRing.closedPoint K,hx.symm⟩
  obtain ⟨v,hv⟩ := ha
  let bad : Set Y := (a ⁻¹ᵁ f.smoothLocus : Set Y)ᶜ
  have hbad : IsClosed bad := (a ⁻¹ᵁ f.smoothLocus).isOpen.isClosed_compl
  have hV : v ∈ bad := by
    change a v ∉ f.smoothLocus
    rwa [hv]
  obtain ⟨w,hw,hwClosed⟩ := nonempty_inter_closedPoints (Z := bad) ⟨v,hV⟩ hbad.isLocallyClosed
  let q := pointOfClosedPoint b w hwClosed
  have hq : q ≫ b = 𝟙 _ := pointOfClosedPoint_comp b w hwClosed
  have hq' : (q ≫ a) ≫ f = s := by
    rw [Category.assoc,pullback.condition,← Category.assoc,hq,Category.id_comp]
  have hW := h (q ≫ a) hq'
  change a (q (IsLocalRing.closedPoint K)) ∈ f.smoothLocus at hW
  rw [show q (IsLocalRing.closedPoint K) = w from pointOfClosedPoint_apply b w hwClosed _] at hW
  exact hw hW

#print axioms fibre_mem_relativeSmoothLocus_of_closedPoints

end
end MumfordUpstream
