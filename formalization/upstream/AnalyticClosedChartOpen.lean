import MumfordUpstream.AnalyticOpenModuleRestriction
import MumfordUpstream.AnalyticImageOpenForms

/-! An algebraic Cartesian square with horizontal open immersions
identifies the analytic inverse image of every chart open. -/

namespace MumfordUpstream.AnalyticOpenModuleRestriction

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.IntrinsicSmoothSchemeMaps
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

variable {D Z X Y : Over complexBase}
  (k : D ⟶ Z) (w : D ⟶ X) (f : Z ⟶ Y) (i : X ⟶ Y)
  [IsOpenImmersion f.left] [IsOpenImmersion w.left]
  (h : IsPullback k.left w.left f.left i.left)

private abbrev T := schemeComplexPoints
private abbrev p := @schemeComplexPoints.map

include h in
private theorem commute : k ≫ f = w ≫ i :=
  Over.OverMorphism.ext h.w

include h in
theorem analyticCartesianOpen_range : Set.range (p w) = (p i) ⁻¹' Set.range (p f) := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨p k x,congrArg (fun a : D ⟶ Y => p a x) (commute k w f i h)⟩
  · rintro ⟨z,hz⟩
    have hz₀ : z.left ≫ f.left = y.left ≫ i.left :=
      congrArg (fun a : schemeComplexPoints Y => a.left) hz
    let x₀ := h.lift z.left y.left hz₀
    have hx : x₀ ≫ D.hom = 𝟙 complexBase := by
      rw [← Over.w k,← Category.assoc,h.lift_fst,Over.w z]
      rfl
    let x : T D := Over.homMk x₀ hx
    exact ⟨x,Over.OverMorphism.ext (h.lift_snd z.left y.left hz₀)⟩

variable [IsIntegral D.left] [Smooth D.hom] [IsIntegral Z.left] [Smooth Z.hom]
  [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]

private abbrev E (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  RegularSmoothness.NativeModel Z

def analyticCartesianOpenMap (B : Opens (T Z)) :
    preimageOpen k B → preimageOpen i ((openImageFunctor f).obj B) :=
  fun x => ⟨p w x.1,⟨p k x.1,x.2,congrArg (fun a : D ⟶ Y => p a x.val) (commute k w f i h)⟩⟩

theorem analyticCartesianOpenMap_bijective (B : Opens (T Z)) :
    Function.Bijective (analyticCartesianOpenMap k w f i h B) := by
  let hw := (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion w).injective
  let hf := (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion f).injective
  constructor
  · intro a b hab
    exact Subtype.ext (hw (congrArg Subtype.val hab))
  · intro y
    obtain ⟨z,hz,he⟩ := y.property
    have hy : y.val ∈ Set.range (p w) :=
      (analyticCartesianOpen_range k w f i h).symm ▸ (show y.val ∈ (p i) ⁻¹' Set.range (p f) from ⟨z,he⟩)
    obtain ⟨x,hx⟩ := hy
    have hc : p f (p k x) = p i (p w x) := congrArg (fun a : D ⟶ Y => p a x) (commute k w f i h)
    have he' : p k x = z := hf (hc.trans ((congrArg (p i) hx).trans he.symm))
    exact ⟨⟨x,show p k x ∈ B from he'.symm ▸ hz⟩,Subtype.ext hx⟩

include h in
theorem analyticCartesianOpen_preimage (B : Opens (T Z)) :
    preimageOpen w (preimageOpen i ((openImageFunctor f).obj B)) = preimageOpen k B := by
  ext x
  constructor
  · rintro ⟨z,hz,he⟩
    have hc : p f (p k x) = p i (p w x) := congrArg (fun a : D ⟶ Y => p a x) (commute k w f i h)
    have he' : p k x = z := (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion f).injective
      (hc.trans he.symm)
    show p k x ∈ B
    exact he'.symm ▸ hz
  · intro hx
    exact ⟨p k x,hx,congrArg (fun a : D ⟶ Y => p a x) (commute k w f i h)⟩

include h in
theorem analyticCartesianOpen_subset_range (B : Opens (T Z)) :
    (preimageOpen i ((openImageFunctor f).obj B) : Set (T X)) ⊆ Set.range (p w) := by
  intro y hy
  rw [analyticCartesianOpen_range k w f i h]
  obtain ⟨z,_,he⟩ := hy
  exact ⟨z,he⟩

#print axioms analyticCartesianOpen_range
#print axioms analyticCartesianOpen_preimage
#print axioms analyticCartesianOpen_subset_range

end
end MumfordUpstream.AnalyticOpenModuleRestriction
