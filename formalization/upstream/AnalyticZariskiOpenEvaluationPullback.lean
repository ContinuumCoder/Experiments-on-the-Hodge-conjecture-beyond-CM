import MumfordUpstream.ClosedOrdinaryResiduePointReadout
import MumfordUpstream.ClosedCartierSectionQuotient

/-! Evaluation of an algebraic section on an analytic Zariski open
commutes with restriction along a morphism of complex schemes. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open scoped Manifold ContDiff

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

open Open.AffineIsoEvaluation

variable {X Y : Over complexBase} (f : X ⟶ Y) (U : Y.left.Opens)

private abbrev W := f.left ⁻¹ᵁ U
private abbrev fX := openInclusion X (W f U)
private abbrev fY := openInclusion Y U

private def openMap : openOver X (W f U) ⟶ openOver Y U :=
  Over.homMk (f.left ∣_ U) (by
    change (f.left ∣_ U) ≫ (U.ι ≫ Y.hom) = (W f U).ι ≫ X.hom
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, f.w])

private theorem openMap_comp : openMap f U ≫ fY U = fX f U ≫ f :=
  Over.OverMorphism.ext (morphismRestrict_ι f.left U)

private theorem openMap_appTop :
    (openMap f U).left.appTop ≫ (W f U).topIso.hom = U.topIso.hom ≫ f.left.app U := by
  change (f.left ∣_ U).appTop ≫ (W f U).topIso.hom = _
  rw [← f.left.resLE_eq_morphismRestrict,Scheme.Hom.appTop,Scheme.Hom.resLE_app_top,
    Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id,Scheme.Hom.appLE_eq_app]

theorem sectionEvaluationOn_pullback_open
    (x : analyticOpen X (W f U))
    (hx : schemeComplexPoints.map f x.val ∈ analyticOpen Y U) (a : Γ(Y.left,U)) :
    sectionEvaluationOn X (W f U) (f.left.app U a) x =
    sectionEvaluationOn Y U a ⟨schemeComplexPoints.map f x.val,hx⟩ := by
  let u := (openPointHomeomorph X (W f U)).symm x
  let v := (openPointHomeomorph Y U).symm (⟨schemeComplexPoints.map f x.val,hx⟩ : analyticOpen Y U)
  let g := openMap f U
  let y := schemeComplexPoints.map g u
  have hu : schemeComplexPoints.map (fX f U) u = x.val :=
    congrArg Subtype.val ((openPointHomeomorph X (W f U)).apply_symm_apply x)
  have hv : schemeComplexPoints.map (fY U) v = schemeComplexPoints.map f x.val :=
    congrArg Subtype.val ((openPointHomeomorph Y U).apply_symm_apply ⟨schemeComplexPoints.map f x.val,hx⟩)
  have hxy : schemeComplexPoints.map (fY U) y = schemeComplexPoints.map (fY U) v := by
    rw [hv,← hu,← schemeComplexPoints.map_comp,← schemeComplexPoints.map_comp,openMap_comp]
  have hy : y = v := (openPointHomeomorph Y U).injective (Subtype.ext hxy)
  have hg := ConcreteCategory.congr_hom (openMap_appTop f U) (U.topIso.inv a)
  change (W f U).topIso.hom (g.left.appTop (U.topIso.inv a)) =
    f.left.app U (U.topIso.hom (U.topIso.inv a)) at hg
  rw [Iso.inv_hom_id_apply] at hg
  have hg' : g.left.appTop (U.topIso.inv a) = (W f U).topIso.inv (f.left.app U a) :=
    (ConcreteCategory.bijective_of_isIso (W f U).topIso.hom).1
      (hg.trans (Iso.inv_hom_id_apply (W f U).topIso (f.left.app U a)).symm)
  change RegularFunctions.globalEvaluation u ((W f U).topIso.inv (f.left.app U a)) =
    RegularFunctions.globalEvaluation v (U.topIso.inv a)
  exact (congrArg (RegularFunctions.globalEvaluation u) hg'.symm).trans
    ((RegularFunctions.globalEvaluation_map g u (U.topIso.inv a)).symm.trans
      (congrArg (fun p => RegularFunctions.globalEvaluation p (U.topIso.inv a)) hy))

#print axioms sectionEvaluationOn_pullback_open

variable [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]
  {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

theorem analyticChartOpenEvaluation_pullback
    {V : Opens (schemeComplexPoints Y)} {V' : Opens (schemeComplexPoints X)}
    (hV : V ≤ analyticOpen Y U) (hV' : V' ≤ analyticOpen X (W f U))
    (S : Opens E) (T : Opens F) (e : S → V) (e' : T → V')
    (he : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,RegularSmoothness.NativeModel Y) ∞ e)
    (he' : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,RegularSmoothness.NativeModel X) ∞ e')
    (j : T → S)
    (h : ∀ x, schemeComplexPoints.map f (e' x).val = (e (j x)).val)
    (a : Γ(Y.left,U)) (x : T) :
    analyticChartOpenEvaluation X (W f U) V' hV' T e' he' (f.left.app U a) x =
      analyticChartOpenEvaluation Y U V hV S e he a (j x) := by
  let x' : analyticOpen X (W f U) := ⟨(e' x).val, hV' (e' x).property⟩
  let y : analyticOpen Y U := ⟨(e (j x)).val, hV (e (j x)).property⟩
  have hxy : schemeComplexPoints.map f x'.val ∈ analyticOpen Y U := (h x).symm ▸ y.property
  change sectionEvaluationOn X (W f U) (f.left.app U a) x' =
    sectionEvaluationOn Y U a y
  exact (sectionEvaluationOn_pullback_open f U x' hxy a).trans
    (congrArg (sectionEvaluationOn Y U a) (Subtype.ext (h x)))

#print axioms analyticChartOpenEvaluation_pullback

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
