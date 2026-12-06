import MumfordUpstream.CartierLogAlgebraicComplementComposition

/-! Analytification of a logarithmic coefficient is compatible with
the normalized restriction to a smaller actual open pair. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory
open MumfordUpstream.AnalyticPoleComplementMap
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4900000
set_option maxRecDepth 11000

variable {X Y U : Over complexBase} (f : X ⟶ Y) (j : U ⟶ X)
  [IsOpenImmersion f.left] [IsOpenImmersion j.left] [IsOpenImmersion (j ≫ f).left]
  [IsIntegral X.left] [Smooth X.hom] [IsIntegral U.left] [Smooth U.hom]
  {E : Scheme.{0}} (i : E ⟶ Y.left)
  (hC : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i))
  {D : Scheme.{0}} (i' : D ⟶ X.left)
  (hD : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i'))
  (h : ∀ x : E, i x ∉ (j ≫ f).left.opensRange) (h' : ∀ x : D, i' x ∉ j.left.opensRange)
  (q : ℕ)

private abbrev M := cartierLogModule Y i q hC
private abbrev N := cartierLogModule X i' q hD
private abbrev r := regularToCartierLogModule Y i q hC
private abbrev r' := regularToCartierLogModule X i' q hD
private abbrev F := Scheme.Modules.restrictFunctor f.left
private abbrev a := Scheme.Modules.restrictAdjunction f.left
private abbrev P := Scheme.Modules.pushforward f.left
private abbrev Q := Scheme.Modules.pushforward j.left
private abbrev G := Scheme.Modules.pushforward (j ≫ f).left
private abbrev φ := Scheme.Modules.pushforwardComp j.left f.left
private abbrev π (V : Over complexBase) [IsIntegral V.left] [Smooth V.hom] :=
  StructureMorphism.holomorphicModuleDirectImage V
private abbrev Ω := AnalytifiedForm.analyticHolomorphicFormModuleSheaf U q
private abbrev Ωa := exteriorModuleSheaf U q
private abbrev t := cartierLogAlgebraicComplementMap (j ≫ f) i q hC h

private abbrev formUnit : Ωa (U := U) q ⟶ (π U).obj (Ω (U := U) q) :=
  (StructureMorphism.holomorphicModuleAnalytificationAdjunction U).unit.app (Ωa q) ≫
    (π U).map (Analytification.Term.analytifiedExteriorHolomorphicIso U q).hom

private abbrev onX := analyticCartierLogComplementMap j i' q hD h'
private abbrev η := (StructureMorphism.holomorphicModuleAnalytificationAdjunction X).unit
private abbrev σ := ModulePushforwardSquare.holomorphicModulePushforwardSquareIso j

variable (e : (F f).obj (M i hC q) ⟶ N i' hD q)
  (he : (F f).map (r i hC q) ≫ e = (Exterior.OpenSheaf.exteriorOpenSheafIso f q).hom ≫ r' i' hD q)

include he in
theorem cartierLogAnalyticComplementMap_comp_openAdjunct :
    (a f).homEquiv _ _ e ≫
      (P f).map ((η (X := X)).app (N i' hD q) ≫
        (π X).map (onX j i' hD h' q) ≫ (σ j).inv.app (Ω q)) ≫
      (φ f j).hom.app ((π U).obj (Ω q)) =
    t f j i hC h q ≫ (G f j).map (formUnit (U := U) q) := by
  let α := (a f).homEquiv _ _ e
  let β := cartierLogAlgebraicComplementMap j i' q hD h'
  let u := formUnit (U := U) q
  let J := (σ j).hom.app (Ω q)
  let Q₀ := Q j
  let P₀ := P f
  let G₀ := G f j
  let h'₀ : (η (X := X)).app (N i' hD q) ≫ (π X).map (onX j i' hD h' q) =
      β ≫ Q₀.map u ≫ J :=
    analyticPoleComplementMap_normalization j (N i' hD q) q β
  have h₁ : (η (X := X)).app (N i' hD q) ≫ (π X).map (onX j i' hD h' q) ≫ (σ j).inv.app (Ω q) =
      β ≫ Q₀.map u := by
    rw [← Category.assoc,h'₀]
    change (β ≫ Q₀.map u ≫ ((σ j).app (Ω q)).hom) ≫ ((σ j).app (Ω q)).inv = _
    rw [Category.assoc β,Category.assoc (Q₀.map u),Iso.hom_inv_id,Category.comp_id]
  have hn : P₀.map (Q₀.map u) ≫ (φ f j).hom.app ((π U).obj (Ω q)) =
      (φ f j).hom.app (Ωa q) ≫ G₀.map u := (φ f j).hom.naturality u
  let s := (φ f j).hom.app ((π U).obj (Ω q))
  let z := (φ f j).hom.app (Ωa q)
  change α ≫ P₀.map ((η (X := X)).app (N i' hD q) ≫
    (π X).map (onX j i' hD h' q) ≫ (σ j).inv.app (Ω q)) ≫ s = _
  rw [h₁,P₀.map_comp]
  calc
    α ≫ (P₀.map β ≫ P₀.map (Q₀.map u)) ≫ s =
        (α ≫ P₀.map β) ≫ (P₀.map (Q₀.map u) ≫ s) := by simp only [Category.assoc]
    _ = (α ≫ P₀.map β) ≫ z ≫ G₀.map u := congrArg ((α ≫ P₀.map β) ≫ ·) hn
    _ = t f j i hC h q ≫ G₀.map u := by
      rw [← Category.assoc (α ≫ P₀.map β),Category.assoc α]
      exact congrArg (· ≫ G₀.map u) (cartierLogAlgebraicComplementMap_comp_openAdjunct
        f j i hC i' hD h h' q e he)

#print axioms cartierLogAnalyticComplementMap_comp_openAdjunct

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
