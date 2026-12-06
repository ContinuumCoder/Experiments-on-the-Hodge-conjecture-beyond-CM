import MumfordUpstream.StratifiedProductFiber

/-! A product chart transported along a homeomorphism over the base
compares the same marked fibres. -/

namespace MumfordUpstream.StratifiedProductFiber

open CategoryTheory Set TopologicalSpace
open Mumford.FiberBettiStalk

noncomputable section

variable {X Y S : TopCat.{0}} {f : X ⟶ S} {g : Y ⟶ S} {s : S} {V : Opens S}

def StratifiedProductChart.of_homeomorph {R : Set X} {T : Set Y}
    (e : X ≃ₜ Y) (he : ∀ x, g (e x) = f x)
    (hReg : ∀ x, e x ∈ T ↔ x ∈ R) (C : StratifiedProductChart g T s V) :
    StratifiedProductChart f R s V := by
  have hTotal : ∀ x : X, x ∈ f ⁻¹' (V : Set S) ↔ e x ∈ g ⁻¹' (V : Set S) := by
    intro x
    change f x ∈ V ↔ g (e x) ∈ V
    rw [he]
  have hFibre : ∀ x : X, x ∈ f ⁻¹' {s} ↔ e x ∈ g ⁻¹' {s} := by
    intro x
    change f x = s ↔ g (e x) = s
    rw [he]
  let E₁ : ↥(f ⁻¹' (V : Set S)) ≃ₜ ↥(g ⁻¹' (V : Set S)) := e.subtype hTotal
  let E₂ : fiberSpace f s ≃ₜ fiberSpace g s := e.subtype hFibre
  let U := ((Homeomorph.refl V).prodCongr E₂).trans (C.homeomorph.trans E₁.symm)
  have hv (z : ↥(g ⁻¹' (V : Set S))) : e (E₁.symm z).val = z.val := e.apply_symm_apply _
  refine ⟨U,?_,?_⟩
  · intro y
    change f (E₁.symm (C.homeomorph (y.1,E₂ y.2))).val = y.1.val
    rw [← he,hv]
    exact C.projection (y.1,E₂ y.2)
  · intro y
    change (E₁.symm (C.homeomorph (y.1,E₂ y.2))).val ∈ R ↔ y.2.val ∈ R
    rw [← hReg (E₁.symm _).val,hv,C.regular]
    exact hReg y.2.val

#print axioms StratifiedProductChart.of_homeomorph

end
end MumfordUpstream.StratifiedProductFiber
