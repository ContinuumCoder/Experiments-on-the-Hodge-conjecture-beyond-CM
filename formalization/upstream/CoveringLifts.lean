import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Homotopy.Lifting

/-! # Lifting maps to a cover and restriction to a face -/

namespace MumfordUpstream.CoveringLifts

open CategoryTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E X A B : TopCat.{0}} (p : E ⟶ X)

/-- All genuine continuous lifts of the map, indexed without a choice of
local sheet numbering. -/
def Lift (s : A ⟶ X) := {t : A ⟶ E // t ≫ p = s}

/-- Evaluation at a point gives a bijection between the lifts and the
actual fibre of a covering map at its image. -/
def liftEvalEquiv (hp : IsCoveringMap p) [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    (s : A ⟶ X) (a : A) : Lift p s ≃ {e : E // p e = s a} := by
  let f : Lift p s → {e : E // p e = s a} := fun t =>
    ⟨t.val a, congrArg (fun w : A ⟶ X => w a) t.property⟩
  apply Equiv.ofBijective f
  have hd (t : Lift p s) : (p : E → X) ∘ t.val.hom = s.hom := by
    funext b
    exact congrArg (fun w : A ⟶ X => w b) t.property
  constructor
  · intro t₁ t₂ h
    obtain ⟨j, hj, hu⟩ := hp.existsUnique_continuousMap_lifts s.hom a (f t₁).val (f t₁).property
    apply Subtype.ext
    apply TopCat.ext
    intro b
    have h₁ : t₁.val.hom = j := hu _ ⟨rfl, hd t₁⟩
    have h₂ : t₂.val.hom = j := hu _ ⟨congrArg Subtype.val h.symm, hd t₂⟩
    exact congrArg (fun w : C(A, E) => w b) (h₁.trans h₂.symm)
  · intro e
    obtain ⟨j, hj, _⟩ := hp.existsUnique_continuousMap_lifts s.hom a e.val e.property
    have he : TopCat.ofHom j ≫ p = s := by
      apply TopCat.ext
      intro b
      exact congrFun hj.2 b
    exact ⟨⟨TopCat.ofHom j, he⟩, Subtype.ext hj.1⟩

/-- Pull a lift back along an arbitrary continuous map of domains. -/
def restrictLift (s : A ⟶ X) (u : B ⟶ A) (t : Lift p s) : Lift p (u ≫ s) :=
  ⟨u ≫ t.val, Category.assoc _ _ _ |>.trans (congrArg (u ≫ ·) t.property)⟩

/-- Restriction of lifts is a bijection for simply connected source and
target domains. This applies to every face of a singular simplex,
including when the first vertex changes. -/
theorem bijective_restrictLift (hp : IsCoveringMap p)
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    [SimplyConnectedSpace B] [LocallyPathConnectedSpace B]
    (s : A ⟶ X) (u : B ⟶ A) (b : B) : Function.Bijective (restrictLift p s u) := by
  let ea := liftEvalEquiv p hp s (u b)
  let eb := liftEvalEquiv p hp (u ≫ s) b
  have he : restrictLift p s u = fun t => eb.symm (ea t) := by
    funext t
    apply eb.injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [he]
  exact eb.symm.bijective.comp ea.bijective

#print axioms liftEvalEquiv
#print axioms bijective_restrictLift

end

end MumfordUpstream.CoveringLifts
