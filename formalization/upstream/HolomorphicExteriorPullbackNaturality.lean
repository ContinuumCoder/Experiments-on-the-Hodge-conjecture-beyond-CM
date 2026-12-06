import MumfordUpstream.NativeHolomorphicExteriorPullback
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.FormNaturality

/-! At every Zariski open, the native analytic pullback of a realized
algebraic form is the realization of its algebraic pullback. -/

namespace MumfordUpstream.NativeHolomorphicExteriorPullback

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Crystalline.Cohomology.AlgebraicForms.AlgebraicDeRham
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

attribute [local instance] Algebraic.Sheaves.sectionAlgebra

variable {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
  [IsIntegral Y.left] [Smooth Y.hom] (f : X ⟶ Y)

theorem openHolomorphicCochainMap_pullback (U : Y.left.Opens) (q : ℕ)
    (a : Algebraic.Forms.Form Γ(Y.left,U) q) :
    (Algebraic.Holomorphic.openHolomorphicCochainMap X (f.left ⁻¹ᵁ U)).f q
        (Algebraic.Forms.pullback (sectionPullback f U) q a) =
      (holomorphicExteriorToPushforward f q).val.app (op (Open.AffineIsoEvaluation.analyticOpen Y U))
        ((Algebraic.Holomorphic.openHolomorphicCochainMap Y U).f q a) := by
  rw [holomorphicExteriorToPushforward_apply]
  let Z := f.left ⁻¹ᵁ U
  let g := analyticOpenRestriction f (Open.AffineIsoEvaluation.analyticOpen Y U)
  let hg := analyticOpenRestriction_contMDiff f (Open.AffineIsoEvaluation.analyticOpen Y U)
  exact FormNaturality.Smooth.holomorphicFormMap_naturality
    (Open.AffineIsoEvaluation.sectionEvaluationOn X Z)
    (Open.SmoothEvaluation.sectionEvaluationOn_smooth X Z)
    (OAI.AlgebraicGeometry.HodgeConjecture.CMExtraction.HolomorphicSections.Kaehler.sectionEvaluationOn_holomorphic X Z)
    (Open.AffineIsoEvaluation.sectionEvaluationOn Y U)
    (Open.SmoothEvaluation.sectionEvaluationOn_smooth Y U)
    (OAI.AlgebraicGeometry.HodgeConjecture.CMExtraction.HolomorphicSections.Kaehler.sectionEvaluationOn_holomorphic Y U)
    (sectionPullback f U) g hg (Open.EvaluationNaturality.sectionEvaluationOn_pullback f U) q a

theorem exteriorToHolomorphicModuleApp_pullback (U : Y.left.Opens) (q : ℕ)
    (a : (Exterior.ModuleSheaf.exteriorFormsModulePresheaf Y q).obj (op U)) :
    AnalytifiedForm.exteriorToHolomorphicModuleApp X (op (f.left ⁻¹ᵁ U)) q
        (formsMap (CommAlgCat.ofHom (sectionPullback f U)) q a) =
      (holomorphicExteriorToPushforward f q).val.app (op (Open.AffineIsoEvaluation.analyticOpen Y U))
        (AnalytifiedForm.exteriorToHolomorphicModuleApp Y (op U) q a) := by
  obtain ⟨b,rfl⟩ := (Exterior.Forms.exteriorFormsEquiv Γ(Y.left,U) q).surjective a
  rw [← Exterior.Forms.exteriorFormsEquiv_naturality,
    AnalytifiedForm.exteriorToHolomorphicModuleApp_normalization,
    AnalytifiedForm.exteriorToHolomorphicModuleApp_normalization]
  exact openHolomorphicCochainMap_pullback f U q b

#print axioms openHolomorphicCochainMap_pullback
#print axioms exteriorToHolomorphicModuleApp_pullback

end
end MumfordUpstream.NativeHolomorphicExteriorPullback
