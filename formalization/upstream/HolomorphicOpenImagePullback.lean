import MumfordUpstream.AnalyticClosedChartFormTransport
import MumfordUpstream.AnalyticOpenAdjointSections
import MumfordUpstream.HolomorphicOpenDiffeomorphPointReadout

/-! Pull back an ordinary form through the specified analytic coordinate
map into an affine Zariski chart or its closed divisor. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open MumfordUpstream.AnalyticOpenModuleRestriction MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.IntrinsicSmoothSchemeMaps
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open scoped Manifold ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

private abbrev E (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] :=
  RegularSmoothness.NativeModel X

variable {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
  [IsIntegral Y.left] [Smooth Y.hom] (f : X ⟶ Y)

theorem holomorphicExterior_pullback_reindex
    (U : Opens (schemeComplexPoints Y)) (B : Opens (schemeComplexPoints X))
    (e : preimageOpen f U = B) (q : ℕ) (a : DeRhamComplex.forms (E Y) U q) :
    (AnalytifiedForm.analyticHolomorphicFormModuleSheaf X q).val.map (eqToHom (congrArg op e))
      ((holomorphicExteriorToPushforward f q).val.app (op U) a) =
    HolomorphicPullback.pullback ((analyticOpenRestriction f U) ∘ (Opens.inclusion e.ge))
      ((analyticOpenRestriction_contMDiff f U).comp
        (contMDiff_inclusion (I := 𝓘(ℂ,E X)) (n := ∞) e.ge)) q a := by
  subst B
  let P := (AnalytifiedForm.analyticHolomorphicFormModuleSheaf X q).val
  let P₀ := (PresheafOfModules.toPresheaf _).obj P
  let z := (holomorphicExteriorToPushforward f q).val.app (op U) a
  have hId : (eqToHom (congrArg op (rfl : preimageOpen f U = preimageOpen f U))) =
      𝟙 (op (preimageOpen f U)) := Subsingleton.elim _ _
  rw [hId]
  exact (ConcreteCategory.congr_hom (P₀.map_id (op (preimageOpen f U))) z).trans rfl

variable [IsOpenImmersion f.left]

private abbrev C (B : Opens (schemeComplexPoints X)) := (openImageFunctor f).obj B

def analyticChartOpenImageMap (B : Opens (schemeComplexPoints X)) : B → C f B :=
  fun x => ⟨schemeComplexPoints.map f x.val,⟨x.val,x.property,rfl⟩⟩

theorem analyticChartOpenImageMap_smooth (B : Opens (schemeComplexPoints X)) :
    ContMDiff 𝓘(ℂ,E X) 𝓘(ℂ,E Y) ∞ (analyticChartOpenImageMap f B) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (contMDiff_nativeScheme_map f ∞).comp contMDiff_subtype_val

theorem holomorphicOpenImagePullback (B : Opens (schemeComplexPoints X)) (q : ℕ)
    (a : DeRhamComplex.forms (E Y) (C f B) q) :
    (AnalytifiedForm.analyticHolomorphicFormModuleSheaf X q).val.map
      (eqToHom (congrArg op (preimage_openImage f B)))
      ((holomorphicExteriorToPushforward f q).val.app (op (C f B)) a) =
    HolomorphicPullback.pullback (analyticChartOpenImageMap f B) (analyticChartOpenImageMap_smooth f B) q a :=
  (holomorphicExterior_pullback_reindex f (C f B) B (preimage_openImage f B) q a).trans rfl

variable {D Z : Over complexBase} [IsIntegral D.left] [Smooth D.hom]
  [IsIntegral Z.left] [Smooth Z.hom]
  (k : D ⟶ Z) (w : D ⟶ X) (g : Z ⟶ Y)
  [IsOpenImmersion w.left] [IsOpenImmersion g.left] (h : IsPullback k.left w.left g.left f.left)

omit [IsOpenImmersion f.left] in
theorem analyticCartesianOpenMap_smooth (B : Opens (schemeComplexPoints Z)) :
    ContMDiff 𝓘(ℂ,E D) 𝓘(ℂ,E X) ∞ (analyticCartesianOpenMap k w g f h B) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (contMDiff_nativeScheme_map w ∞).comp contMDiff_subtype_val

omit [IsOpenImmersion f.left] in
theorem holomorphicClosedChartPullback (B : Opens (schemeComplexPoints Z)) (q : ℕ)
    (a : DeRhamComplex.forms (E X) (preimageOpen f (C g B)) q) :
    analyticClosedChartFormPullback k w g f h B q a =
      HolomorphicPullback.pullback (analyticCartesianOpenMap k w g f h B)
        (analyticCartesianOpenMap_smooth f k w g h B) q a := by
  exact (analyticClosedChartFormPullback_apply k w g f h B q a).trans
    ((holomorphicExterior_pullback_reindex w (preimageOpen f (C g B)) (preimageOpen k B)
      (analyticCartesianOpen_preimage k w g f h B) q a).trans rfl)

#print axioms holomorphicOpenImagePullback
#print axioms holomorphicClosedChartPullback

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
