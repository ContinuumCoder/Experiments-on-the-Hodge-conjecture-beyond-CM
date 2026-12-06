import MumfordUpstream.AnalyticCartierOpenChartComparison
import MumfordUpstream.AnalyticOpenAdjointComposition
import MumfordUpstream.AnalyticPushforwardCompositionReadout

/-! The actual Cartier module map, evaluated on the image of an analytic chart. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MumfordUpstream.AnalyticOpenModuleRestriction
open MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option maxHeartbeats 8600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {Y V Z W : Over complexBase} [IsIntegral Y.left] [Smooth Y.hom]
  [IsIntegral V.left] [Smooth V.hom] [IsIntegral Z.left] [Smooth Z.hom]
  [IsIntegral W.left] [Smooth W.hom]
  (j : V ⟶ Y) (j' : W ⟶ Z) (f : Z ⟶ Y) (u : W ⟶ V)
  [IsOpenImmersion j.left] [IsOpenImmersion j'.left] [IsOpenImmersion f.left]
  (hcomm : u ≫ j = j' ≫ f)

private abbrev L (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] :=
  StructureMorphism.algebraicModuleHolomorphicAnalytification X
private abbrev J {A B : Over complexBase} [IsIntegral A.left] [Smooth A.hom]
    [IsIntegral B.left] [Smooth B.hom] (a : A ⟶ B) :=
  ModulePushforwardSquare.analyticHolomorphicModulePushforward a
private abbrev Ω (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] (q : ℕ) :=
  AnalytifiedForm.analyticHolomorphicFormModuleSheaf X q

variable {D D' : Scheme.{0}} (i : D ⟶ Y.left) (i' : D' ⟶ Z.left) (q : ℕ)
  (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i))
  (hI' : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i'))
  (h : ∀ x : D, i x ∉ j.left.opensRange) (h' : ∀ x : D', i' x ∉ j'.left.opensRange)

private abbrev M := cartierLogModule Y i q hI
private abbrev M' := cartierLogModule Z i' q hI'
private abbrev R := Scheme.Modules.restrictFunctor f.left

variable (a : (R f).obj (M i q hI) ≅ M' i' q hI')
  (ha : (R f).map (regularToCartierLogModule Y i q hI) ≫ a.hom =
    (Exterior.OpenSheaf.exteriorOpenSheafIso f q).hom ≫ regularToCartierLogModule Z i' q hI')

/-- The map on the common complement before identifying the preimage of
the chart image with the chart itself. -/
def analyticCartierChartComparisonRaw : (J j).obj (Ω V q) ⟶ (J (j' ≫ f)).obj (Ω W q) :=
  (J j).map (holomorphicExteriorToPushforward u q) ≫
    (analyticHolomorphicModulePushforwardCompIso u j).hom.app (Ω W q) ≫
    (analyticHolomorphicPushforwardEq hcomm).hom.app (Ω W q)

private theorem moduleHom_comp_apply {X : Type} [Category X] {J₀ : GrothendieckTopology X}
    {O : Sheaf J₀ RingCat.{0}} {L M N : SheafOfModules.{0} O}
    (f : L ⟶ M) (g : M ⟶ N) (B : Xᵒᵖ) (s : L.val.obj B) :
    (f ≫ g).val.app B s = g.val.app B (f.val.app B s) := rfl

include ha in
theorem analyticCartierChartComparisonRaw_apply
    (B : Opens (schemeComplexPoints Z))
    (s : ((L Y).obj (M i q hI)).val.obj (op ((openImageFunctor f).obj B))) :
    ((J j').obj (Ω W q)).val.map (eqToHom (congrArg op (preimage_openImage f B)))
      ((analyticCartierChartComparisonRaw j j' f u hcomm q).val.app (op ((openImageFunctor f).obj B))
        ((analyticCartierLogComplementMap j i q hI h).val.app (op ((openImageFunctor f).obj B)) s)) =
    (analyticCartierLogComplementMap j' i' q hI' h').val.app (op B)
      ((analyticCartierOpenChartIso f i i' q hI hI' a).hom.val.app (op B) s) := by
  let U := (openImageFunctor f).obj B
  let b := (analyticCartierOpenChartIso f i i' q hI hI' a).hom ≫
    analyticCartierLogComplementMap j' i' q hI' h'
  let l := (analyticOpenModuleRestrictionAdjunction f).homEquiv _ _ b
  let m := analyticCartierLogComplementMap j i q hI h
  let t := analyticCartierChartComparisonRaw j j' f u hcomm q
  have e := analyticCartierOpenChart_complement j j' f u hcomm i i' q hI hI' h h' a ha
  have hv := analyticHolomorphicModulePushforwardCompIso_apply_composition_of_eq j' f (Ω W q) U
    m t l e s
  have hs := analyticOpenModuleAdjoint_apply_composition_of_eq f
    (analyticCartierOpenChartIso f i i' q hI hI' a).hom
    (analyticCartierLogComplementMap j' i' q hI' h') B s
    (t.val.app (op U) (m.val.app (op U) s)) hv
  dsimp only [m,t,U] at hs
  exact hs

#print axioms analyticCartierChartComparisonRaw_apply

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
