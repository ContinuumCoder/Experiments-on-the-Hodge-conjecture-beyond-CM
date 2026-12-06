import MumfordUpstream.RelativeSupportedCochainPresheaf
import MumfordUpstream.RelativeSupportPullback

/-! Pullback of the literal relative cochain presheaf along maps of pairs. -/

namespace MumfordUpstream.RelativeSheafRationalComplex

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set Opposite HomologicalComplex
open MumfordUpstream.RelativeSupportPullback
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev Ab := AddCommGrpCat.{0}
private abbrev c := ComplexShape.up ℕ
private abbrev F (K : Type) [Field K] := (forget₂ (ModuleCat.{0} K) Ab).mapHomologicalComplex c ⋙
  ComplexShape.embeddingUpNat.extendFunctor Ab
private abbrev V {X Y : TopCat.{0}} (f : X ⟶ Y) (O : Opens Y) := (Opens.map f).obj O

theorem pairCochainPullback_comp {K : Type} [Field K] {X Y Z : TopCat.{0}}
    {U : Set X} {V : Set Y} {W : Set Z} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : MapsTo f U V) (hg : MapsTo g V W) :
    relativeSingularCochainsMap (ModuleCat.of K K) g hg ≫ relativeSingularCochainsMap (ModuleCat.of K K) f hf =
      relativeSingularCochainsMap (ModuleCat.of K K) (f ≫ g) (hg.comp hf) := by
  let M := ModuleCat.of K K
  apply (cancel_mono (relativeCochainInclusion M X U)).mp
  rw [Category.assoc,relativeCochainInclusion_naturality,← Category.assoc,
    relativeCochainInclusion_naturality,Category.assoc,← Functor.singularPullback_comp,
    relativeCochainInclusion_naturality]

/-- Pullback on the relative groups is induced by the compatible maps of
the literal cochain kernels on all opens. -/
def relativeCochainPresheafPullback {X Y : TopCat.{0}} (f : X ⟶ Y) (O : Opens Y) (K : Type) [Field K] :
    relativeCochainPresheaf (ModuleCat.of K K) Y (O : Set Y) ⟶
      (Opens.map f).op ⋙ relativeCochainPresheaf (ModuleCat.of K K) X (V f O : Set X) where
  app U := relativeSingularCochainsMap (ModuleCat.of K K) (inverseImageOpenMap f U.unop) (fun _ hx => hx)
  naturality U W j := by
    let i := (Opens.toTopCat Y).map j.unop
    let k := (Opens.toTopCat X).map ((Opens.map f).map j.unop)
    let g := inverseImageOpenMap f U.unop
    let h := inverseImageOpenMap f W.unop
    let M := ModuleCat.of K K
    let hi : MapsTo i (relativeOpenSubspace (O : Set Y) W.unop)
        (relativeOpenSubspace (O : Set Y) U.unop) := fun _ hx => hx
    let hk : MapsTo k (relativeOpenSubspace (V f O : Set X) ((Opens.map f).obj W.unop))
        (relativeOpenSubspace (V f O : Set X) ((Opens.map f).obj U.unop)) := fun _ hx => hx
    change relativeSingularCochainsMap M i hi ≫ relativeSingularCochainsMap M h (fun _ hx => hx) =
      relativeSingularCochainsMap M g (fun _ hx => hx) ≫ relativeSingularCochainsMap M k hk
    rw [pairCochainPullback_comp,pairCochainPullback_comp]
    rfl

def relativeAdditiveCochainPresheafPullback {X Y : TopCat.{0}} (f : X ⟶ Y) (O : Opens Y) (K : Type) [Field K] :
    relativeAdditiveCochainPresheaf Y O K ⟶ (Opens.map f).op ⋙ relativeAdditiveCochainPresheaf X (V f O) K :=
  Functor.whiskerRight (relativeCochainPresheafPullback f O K) (F K)

#print axioms relativeAdditiveCochainPresheafPullback

end
end MumfordUpstream.RelativeSheafRationalComplex
