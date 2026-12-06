import MumfordUpstream.RelativeCochainPresheafPullback

/-! Literal relative cochains on each open transport by a homeomorphism
of ambient pairs. -/

namespace MumfordUpstream.RelativeSheafRationalComplex

open CategoryTheory Set TopologicalSpace Opposite HomologicalComplex
open RelativeSupportPullback
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : TopCat.{0}} (e : X ≅ Y) (O : Opens Y)

private abbrev P := Opens.map e.hom

def inverseImageOpenIso (V : Opens Y) : TopCat.of ((P e).obj V) ≅ TopCat.of V := by
  let f := inverseImageOpenMap e.hom V
  have hi (y : V) : e.hom (e.inv y.val) ∈ V := by
    rw [show e.hom (e.inv y.val) = y.val from ConcreteCategory.congr_hom e.inv_hom_id y.val]
    exact y.property
  let g : TopCat.of V ⟶ TopCat.of ((P e).obj V) :=
    TopCat.ofHom ⟨fun y => ⟨e.inv y.val,hi y⟩, (e.inv.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  exact ⟨f,g,
    TopCat.ext (fun x => Subtype.ext (ConcreteCategory.congr_hom e.hom_inv_id x.val)),
    TopCat.ext (fun x => Subtype.ext (ConcreteCategory.congr_hom e.inv_hom_id x.val))⟩

private theorem relativeCochainPullback_isIso (K : Type) [Field K] (V : Opens Y) :
    IsIso ((relativeCochainPresheafPullback e.hom O K).app (op V)) := by
  let M := ModuleCat.of K K
  let u := inverseImageOpenIso e V
  let A := relativeOpenSubspace ((P e).obj O : Set X) ((P e).obj V)
  let B := relativeOpenSubspace (O : Set Y) V
  let h : MapsTo u.hom A B := fun _ hx => hx
  let h' : MapsTo u.inv B A := fun y hy => by
    change e.hom (e.inv y.val) ∈ O
    rwa [show e.hom (e.inv y.val) = y.val from ConcreteCategory.congr_hom e.inv_hom_id y.val]
  exact ⟨⟨relativeSingularCochainsMap M u.inv h',
    relativeSingularCochainsMap_comp_eq_id M u.inv u.hom h' h u.inv_hom_id,
    relativeSingularCochainsMap_comp_eq_id M u.hom u.inv h h' u.hom_inv_id⟩⟩

/-- Pullback by a homeomorphism is an isomorphism of the presheaves
of actual additive relative cochains. -/
def relativeAdditiveCochainsHomeomorph (K : Type) [Field K] :
    relativeAdditiveCochainPresheaf Y O K ≅
      (P e).op ⋙ relativeAdditiveCochainPresheaf X ((P e).obj O) K := by
  let f := relativeCochainPresheafPullback e.hom O K
  let : ∀ U, IsIso (f.app U) := fun U => relativeCochainPullback_isIso e O K U.unop
  let : IsIso f := NatIso.isIso_of_isIso_app f
  exact Functor.isoWhiskerRight (asIso f)
    ((forget₂ (ModuleCat.{0} K) AddCommGrpCat.{0}).mapHomologicalComplex (.up ℕ) ⋙
      ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat.{0})

#print axioms relativeAdditiveCochainsHomeomorph

end
end MumfordUpstream.RelativeSheafRationalComplex
