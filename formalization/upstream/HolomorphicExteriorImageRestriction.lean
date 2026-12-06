import MumfordUpstream.HolomorphicAffineFormNaturality
import MumfordUpstream.AlgebraicExteriorModuleSheaf
import OAI.AlgebraicGeometry.Comparison.Betti.Open.ExteriorPresheaf
import OAI.AlgebraicGeometry.Comparison.Betti.Open.EvaluationNaturality

/-! The exterior section comparison and holomorphic pullback agree on
the image of an actual open immersion. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Open
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.IntrinsicSmoothSchemeMaps
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

attribute [local instance] Algebraic.Sheaves.sectionAlgebra

variable {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
  [IsIntegral Y.left] [Smooth Y.hom] (j : X ⟶ Y) [IsOpenImmersion j.left]
  (U : Y.left.Opens) (W : X.left.Opens) (h : j.left ''ᵁ W ≤ U)

private abbrev preimage_le : W ≤ j.left ⁻¹ᵁ U := fun _ hx => h ⟨_,hx,rfl⟩

def exteriorHolomorphicReadout (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom]
    (T : Z.left.Opens) (q : ℕ) (w : exteriorForms Z q (op T)) :
    Holomorphic.DeRhamComplex.forms (RegularSmoothness.NativeModel Z) (AffineIsoEvaluation.analyticOpen Z T) q :=
  (Algebraic.Holomorphic.openHolomorphicCochainMap Z T).f q
    ((Exterior.Forms.exteriorFormsEquiv Γ(Z.left,T) q).symm w)

theorem analyticOpenMap_holomorphic :
    ContMDiff 𝓘(ℂ,RegularSmoothness.NativeModel X) 𝓘(ℂ,RegularSmoothness.NativeModel Y) ∞
      (EvaluationNaturality.analyticOpenMap j U W (preimage_le j U W h)) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact (contMDiff_nativeScheme_map j ∞).comp contMDiff_subtype_val

theorem exteriorHolomorphicReadout_openImage (q : ℕ) (w : exteriorForms Y q (op U)) :
    let f := EvaluationNaturality.analyticOpenMap j U W (preimage_le j U W h)
    exteriorHolomorphicReadout X W q
      (ExteriorPresheaf.exteriorOpenModuleMap j q (op W)
        ((exteriorModulePresheaf Y q).map (homOfLE h).op w)) =
      Holomorphic.HolomorphicPullback.pullback f (analyticOpenMap_holomorphic j U W h) q
        (exteriorHolomorphicReadout Y U q w) := by
  dsimp only
  let k := (homOfLE h).op
  let r := (ExteriorPresheaf.openImageSectionAlgHom j W).comp (Algebraic.Sheaves.sectionRestriction Y k)
  let hWU := preimage_le j U W h
  let f := EvaluationNaturality.analyticOpenMap j U W hWU
  have hr (a : Γ(Y.left,U)) : r a = j.left.appLE U W hWU a := by
    change (Y.left.presheaf.map k ≫ (j.left.appIso W).hom) a = _
    rw [j.left.appIso_hom',j.left.map_appLE]
  have he (a : Γ(Y.left,U)) (x : AffineIsoEvaluation.analyticOpen X W) :
      AffineIsoEvaluation.sectionEvaluationOn X W (r a) x =
        AffineIsoEvaluation.sectionEvaluationOn Y U a (f x) := by
    rw [hr]
    exact EvaluationNaturality.sectionEvaluationOn_appLE j U W hWU a x
  let v := (Exterior.Forms.exteriorFormsEquiv Γ(Y.left,U) q).symm w
  have hv : ExteriorPresheaf.exteriorOpenModuleMap j q (op W)
      ((exteriorModulePresheaf Y q).map k w) =
      Exterior.Forms.exteriorFormsEquiv Γ(X.left,W) q (Algebraic.Forms.pullback r q v) := by
    change formsMap (CommAlgCat.ofHom (ExteriorPresheaf.openImageSectionAlgHom j W)) q
      (formsMap (CommAlgCat.ofHom (Algebraic.Sheaves.sectionRestriction Y k)) q w) = _
    rw [← formsMap_comp,Exterior.Forms.exteriorFormsEquiv_naturality,LinearEquiv.apply_symm_apply]
    rfl
  rw [hv]
  unfold exteriorHolomorphicReadout
  rw [LinearEquiv.symm_apply_apply]
  exact MumfordUpstream.HolomorphicAffineFormNaturality.holomorphicFormMap_naturality
    (AffineIsoEvaluation.sectionEvaluationOn Y U) (AffineIsoEvaluation.sectionEvaluationOn X W)
    (SmoothEvaluation.sectionEvaluationOn_smooth Y U) (SmoothEvaluation.sectionEvaluationOn_smooth X W)
    (OAI.AlgebraicGeometry.HodgeConjecture.CMExtraction.HolomorphicSections.Kaehler.sectionEvaluationOn_holomorphic Y U)
    (OAI.AlgebraicGeometry.HodgeConjecture.CMExtraction.HolomorphicSections.Kaehler.sectionEvaluationOn_holomorphic X W)
    r f (analyticOpenMap_holomorphic j U W h) he q v

#print axioms exteriorHolomorphicReadout_openImage

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
