import MumfordUpstream.AnalyticClosedChartOpen
import MumfordUpstream.AnalyticImageOpenForms

/-! Pullback to a closed part of a Cartesian chart is injective on
ordinary holomorphic forms and preserves the exterior differential. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open MumfordUpstream.AnalyticOpenModuleRestriction MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000

variable {D Z X Y : Over complexBase}
  [IsIntegral D.left] [Smooth D.hom] [IsIntegral Z.left] [Smooth Z.hom]
  [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]
  (k : D ⟶ Z) (w : D ⟶ X) (f : Z ⟶ Y) (i : X ⟶ Y)
  [IsOpenImmersion f.left] [IsOpenImmersion w.left] (h : IsPullback k.left w.left f.left i.left)

private abbrev E (X : Over complexBase) [IsIntegral X.left] [Smooth X.hom] := RegularSmoothness.NativeModel X
private abbrev U (B : Opens (schemeComplexPoints Z)) := preimageOpen i ((openImageFunctor f).obj B)
private abbrev T (B : Opens (schemeComplexPoints Z)) := preimageOpen k B
private abbrev e (B : Opens (schemeComplexPoints Z)) := analyticCartesianOpen_preimage k w f i h B

private def transportOpen {D : Over complexBase} [IsIntegral D.left] [Smooth D.hom]
    {U V : Opens (schemeComplexPoints D)} (e : U = V) (q : ℕ) :
    DeRhamComplex.forms (E D) U q →ₗ[ℂ] DeRhamComplex.forms (E D) V q := by
  subst V
  exact LinearMap.id

private theorem transportOpen_eq {D : Over complexBase} [IsIntegral D.left] [Smooth D.hom]
    {U V : Opens (schemeComplexPoints D)} (e : U = V) (q : ℕ)
    (a : DeRhamComplex.forms (E D) U q) :
    transportOpen e q a = (AnalytifiedForm.analyticHolomorphicFormModuleSheaf D q).val.map
      (eqToHom (congrArg op e)) a := by
  subst V
  let H := (AnalytifiedForm.analyticHolomorphicFormModuleSheaf D q).val
  let H₀ := (PresheafOfModules.toPresheaf _).obj H
  exact (ConcreteCategory.congr_hom (H₀.map_id (op U)) a).symm

private theorem transportOpen_injective {D : Over complexBase} [IsIntegral D.left] [Smooth D.hom]
    {U V : Opens (schemeComplexPoints D)} (e : U = V) (q : ℕ) :
    Function.Injective (transportOpen e q) := by
  subst V
  exact Function.injective_id

private theorem transportOpen_d {D : Over complexBase} [IsIntegral D.left] [Smooth D.hom]
    {U V : Opens (schemeComplexPoints D)} (e : U = V) (q : ℕ)
    (a : DeRhamComplex.forms (E D) U q) :
    transportOpen e (q+1) (DeRhamComplex.differential (E D) U q a) =
      DeRhamComplex.differential (E D) V q (transportOpen e q a) := by
  subst V
  rfl

def analyticClosedChartFormPullback (B : Opens (schemeComplexPoints Z)) (q : ℕ)
    (a : DeRhamComplex.forms (E X) (U f i B) q) : DeRhamComplex.forms (E D) (T k B) q :=
  transportOpen (e k w f i h B) q ((holomorphicExteriorToPushforward w q).val.app (op (U f i B)) a)

theorem analyticClosedChartFormPullback_apply (B : Opens (schemeComplexPoints Z)) (q : ℕ)
    (a : DeRhamComplex.forms (E X) (U f i B) q) :
    analyticClosedChartFormPullback k w f i h B q a =
      (AnalytifiedForm.analyticHolomorphicFormModuleSheaf D q).val.map (eqToHom (congrArg op (e k w f i h B)))
        ((holomorphicExteriorToPushforward w q).val.app (op (U f i B)) a) :=
  transportOpen_eq (e k w f i h B) q _

theorem analyticClosedChartFormPullback_injective (B : Opens (schemeComplexPoints Z)) (q : ℕ) :
    Function.Injective (analyticClosedChartFormPullback k w f i h B q) :=
  (transportOpen_injective (e k w f i h B) q).comp
    (holomorphicExteriorToPushforward_apply_injective w (U f i B)
      (analyticCartesianOpen_subset_range k w f i h B) q)

theorem analyticClosedChartFormPullback_d (B : Opens (schemeComplexPoints Z)) (q : ℕ)
    (a : DeRhamComplex.forms (E X) (U f i B) q) :
    analyticClosedChartFormPullback k w f i h B (q+1) (DeRhamComplex.differential (E X) (U f i B) q a) =
      DeRhamComplex.differential (E D) (T k B) q (analyticClosedChartFormPullback k w f i h B q a) := by
  unfold analyticClosedChartFormPullback
  rw [← holomorphicExteriorToPushforward_d]
  exact transportOpen_d (e k w f i h B) q _

theorem analyticClosedChartFormPullback_neg (B : Opens (schemeComplexPoints Z)) (q : ℕ)
    (a : DeRhamComplex.forms (E X) (U f i B) q) :
    analyticClosedChartFormPullback k w f i h B q (-a) = -analyticClosedChartFormPullback k w f i h B q a := by
  unfold analyticClosedChartFormPullback
  rw [holomorphicExteriorToPushforward_apply,holomorphicExteriorToPushforward_apply,map_neg,map_neg]

#print axioms analyticClosedChartFormPullback_injective
#print axioms analyticClosedChartFormPullback_d

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
