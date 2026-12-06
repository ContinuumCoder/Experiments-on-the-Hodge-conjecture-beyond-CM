import MumfordUpstream.StratifiedProductFiber

/-! Composing horizontal and vertical transports constructs the
stratified product over an open rectangle. The transports need not commute. -/

namespace MumfordUpstream.StratifiedProductFiber

open CategoryTheory Set TopologicalSpace
open Mumford.FiberBettiStalk

noncomputable section
set_option maxHeartbeats 1400000

variable {X S : TopCat.{0}} (f : X ⟶ S) (R : Set X) {s : S} (V : Opens S)
  {I J : Type} [TopologicalSpace I] [TopologicalSpace J]

private abbrev OverRectangle := ↥(f ⁻¹' (V : Set S))

private def basePoint (x : OverRectangle f V) : V := ⟨f x.val,x.property⟩

private lemma continuous_basePoint : Continuous (basePoint f V) :=
  (f.hom.continuous.comp continuous_subtype_val).subtype_mk _

/-- The first transport changes only the first coordinate and the
second transport changes only the second. Each is reversed by
transport to the old coordinate. -/
def stratifiedProductChart_of_coordinateTransport
    (hs : s ∈ V) (e : V ≃ₜ I × J)
    (H : C(I × OverRectangle f V, OverRectangle f V))
    (K : C(J × OverRectangle f V, OverRectangle f V))
    (hH : ∀ i x, e (basePoint f V (H (i,x))) = (i,(e (basePoint f V x)).2))
    (hK : ∀ j x, e (basePoint f V (K (j,x))) = ((e (basePoint f V x)).1,j))
    (hHi : ∀ i x, H ((e (basePoint f V x)).1,H (i,x)) = x)
    (hKi : ∀ j x, K ((e (basePoint f V x)).2,K (j,x)) = x)
    (hHR : ∀ i x, (H (i,x)).val ∈ R ↔ x.val ∈ R)
    (hKR : ∀ j x, (K (j,x)).val ∈ R ↔ x.val ∈ R) :
    StratifiedProductChart f R s V := by
  let b : V := ⟨s,hs⟩
  let f₀ (x : fiberSpace f s) : OverRectangle f V := ⟨x.val,by
    change f x.val ∈ V
    rw [x.property]
    exact hs⟩
  have h₀ (x : fiberSpace f s) : basePoint f V (f₀ x) = b := Subtype.ext x.property
  let forward (y : V × fiberSpace f s) : OverRectangle f V :=
    K ((e y.1).2,H ((e y.1).1,f₀ y.2))
  let back (x : OverRectangle f V) : OverRectangle f V :=
    H ((e b).1,K ((e b).2,x))
  have ht (y : V × fiberSpace f s) : basePoint f V (forward y) = y.1 := by
    apply e.injective
    dsimp [forward]
    rw [hK,hH]
  have hb (x : OverRectangle f V) : basePoint f V (back x) = b := by
    apply e.injective
    dsimp [back]
    rw [hH,hK]
  let inverse (x : OverRectangle f V) : V × fiberSpace f s :=
    (basePoint f V x,⟨(back x).val,congrArg Subtype.val (hb x)⟩)
  refine ⟨⟨⟨forward,inverse,?_,?_⟩,?_,?_⟩,fun y => congrArg Subtype.val (ht y),?_⟩
  · intro y
    apply Prod.ext (ht y)
    apply Subtype.ext
    change (back (forward y)).val = y.2.val
    have h₁ : (e (basePoint f V (H ((e y.1).1,f₀ y.2)))).2 = (e b).2 := by rw [hH,h₀]
    have h₂ : (e (basePoint f V (f₀ y.2))).1 = (e b).1 := by rw [h₀]
    dsimp [forward,back]
    rw [← h₁,hKi,← h₂,hHi]
  · intro x
    change K ((e (basePoint f V x)).2,
      H ((e (basePoint f V x)).1,f₀ (inverse x).2)) = x
    have hF : f₀ (inverse x).2 = back x := Subtype.ext rfl
    have h₁ : (e (basePoint f V (K ((e b).2,x)))).1 = (e (basePoint f V x)).1 := by rw [hK]
    rw [hF,show back x = H ((e b).1,K ((e b).2,x)) by rfl,
      ← h₁,hHi,hKi]
  · have hf₀ : Continuous f₀ := continuous_subtype_val.subtype_mk _
    exact K.continuous.comp ((continuous_snd.comp (e.continuous.comp continuous_fst)).prodMk
      (H.continuous.comp ((continuous_fst.comp (e.continuous.comp continuous_fst)).prodMk
        (hf₀.comp continuous_snd))))
  · have hc : Continuous back := H.continuous.comp (continuous_const.prodMk
      (K.continuous.comp (continuous_const.prodMk continuous_id)))
    exact (continuous_basePoint f V).prodMk ((continuous_subtype_val.comp hc).subtype_mk _)
  · intro y
    exact (hKR _ _).trans (hHR _ _)

#print axioms stratifiedProductChart_of_coordinateTransport

end
end MumfordUpstream.StratifiedProductFiber
