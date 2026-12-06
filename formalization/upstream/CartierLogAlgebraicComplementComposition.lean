import MumfordUpstream.AnalyticCartierComplement
import MumfordUpstream.AlgebraicExteriorOpenPushforward
import MumfordUpstream.AlgebraicExteriorPushforwardComposition

/-! The restriction of a Cartier logarithmic form first to a smaller
ambient and then to its complement is the same ordinary fraction. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

variable {X Y U : Over complexBase} (f : X ⟶ Y) (j : U ⟶ X)
  [IsOpenImmersion f.left] [IsOpenImmersion j.left]
  [IsOpenImmersion (j ≫ f).left]
  {E : Scheme.{0}} (i : E ⟶ Y.left)
  (hC : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i))
  {D : Scheme.{0}} (i' : D ⟶ X.left)
  (hD : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i'))
  (h : ∀ x : E, i x ∉ (j ≫ f).left.opensRange)
  (h' : ∀ x : D, i' x ∉ j.left.opensRange)
  (q : ℕ)

private abbrev M := cartierLogModule Y i q hC
private abbrev N := cartierLogModule X i' q hD
private abbrev Ω (V : Over complexBase) := exteriorModuleSheaf V q
private abbrev r := regularToCartierLogModule Y i q hC
private abbrev r' := regularToCartierLogModule X i' q hD
private abbrev F := Scheme.Modules.restrictFunctor f.left
private abbrev a := Scheme.Modules.restrictAdjunction f.left
private abbrev P := Scheme.Modules.pushforward f.left
private abbrev Q := Scheme.Modules.pushforward j.left
private abbrev c := cartierLogAlgebraicComplementMap j i' q hD h'
private abbrev t := cartierLogAlgebraicComplementMap (j ≫ f) i q hC h

variable (e : (F f).obj (M i hC q) ⟶ N i' hD q)
  (he : (F f).map (r i hC q) ≫ e = (Exterior.OpenSheaf.exteriorOpenSheafIso f q).hom ≫ r' i' hD q)

include he in
theorem cartierLogAlgebraicComplementMap_comp_openAdjunct :
    (a f).homEquiv _ _ e ≫ (P f).map (c j i' hD h' q) ≫
        (Scheme.Modules.pushforwardComp j.left f.left).hom.app (Ω q U) =
      t f j i hC h q := by
  let η := r i hC q
  let p := j ≫ f
  let adj := Scheme.Modules.restrictAdjunction p.left
  let α := (a f).homEquiv _ _ e
  let β := c j i' hD h' q
  let δ := (Scheme.Modules.pushforwardComp j.left f.left).hom.app (Ω q U)
  let S := Scheme.Modules.pushforward p.left
  let γ := t f j i hC h q
  have hn : η ≫ α = exteriorModuleSheafToPushforward f q ≫ (P f).map (r' i' hD q) := by
    rw [← (a f).homEquiv_naturality_left,he,(a f).homEquiv_naturality_right,
      exteriorModuleSheafToPushforward_eq_openAdjunct]
  have hβ : r' i' hD q ≫ β = exteriorModuleSheafToPushforward j q :=
    (cartierLogAlgebraicComplementMap_comp_regular j i' q hD h').trans
      (exteriorModuleSheafToPushforward_eq_openAdjunct j q)
  have hγ : η ≫ γ = exteriorModuleSheafToPushforward p q :=
    (cartierLogAlgebraicComplementMap_comp_regular p i q hC h).trans
      (exteriorModuleSheafToPushforward_eq_openAdjunct p q)
  have hEq : η ≫ (α ≫ (P f).map β ≫ δ) = η ≫ γ := by
    rw [← Category.assoc η α,hn,hγ,Category.assoc,← Functor.map_comp_assoc,hβ]
    exact exteriorModuleSheafToPushforward_comp j f q
  let : IsIso ((Scheme.Modules.restrictFunctor p.left).map η) :=
    regularToCartierLogModule_restrict_isIso Y i p.left q hC h
  apply (adj.homEquiv (M i hC q) (Ω q U)).symm.injective
  apply (cancel_epi ((Scheme.Modules.restrictFunctor p.left).map η)).mp
  exact ((adj.homEquiv_naturality_left_symm η (α ≫ (P f).map β ≫ δ)).symm.trans
    ((congrArg ((adj.homEquiv (Ω q Y) (Ω q U)).symm) hEq).trans
      (adj.homEquiv_naturality_left_symm η γ)))

#print axioms cartierLogAlgebraicComplementMap_comp_openAdjunct

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
