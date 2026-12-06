import MumfordUpstream.AnalyticZariskiOpenEvaluationPullback
import MumfordUpstream.AnalyticExteriorChartEvaluation
import MumfordUpstream.OrdinaryExteriorFromSpecSections

/-! Interpret a section on an affine Zariski open at its actual
analytic affine model point. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Open.AffineIsoEvaluation
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

private theorem sectionEvaluation_eq_top {X : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
    (W : X.left.Opens) (h : W = ⊤)
    (z : schemeComplexPoints X) (hz : z ∈ analyticOpen X W) (s : Γ(X.left,W)) :
    sectionEvaluationOn X W s ⟨z,hz⟩ =
      RegularFunctions.globalEvaluation z (X.left.presheaf.map (homOfLE h.ge).op s) := by
  subst W
  have hId : (homOfLE (le_refl (⊤ : X.left.Opens))).op = 𝟙 _ := Subsingleton.elim _ _
  rw [hId,X.left.presheaf.map_id,ConcreteCategory.id_apply]
  exact sectionEvaluationOn_top_value X s ⟨z,hz⟩

variable (Y : Over complexBase) {U : Y.left.Opens} (hU : IsAffineOpen U)

private abbrev A : CommRingCat.{0} := Γ(Y.left,U)
private abbrev X := affineComplexScheme (A (U := U))
private abbrev f := overAffineFromSpec Y hU

variable [IsIntegral (X Y (U := U)).left] [Smooth (X Y (U := U)).hom]

theorem sectionEvaluationOn_fromSpec (z : schemeComplexPoints (X Y (U := U)))
    (hz : schemeComplexPoints.map (f Y hU) z ∈ analyticOpen Y U) (s : Γ(Y.left,U)) :
    sectionEvaluationOn Y U s ⟨schemeComplexPoints.map (f Y hU) z,hz⟩ =
      RegularFunctions.globalEvaluation z (affineTopEquation (A (U := U)) s) := by
  let p := f Y hU
  let W := p.left ⁻¹ᵁ U
  let hW : W = ⊤ := hU.fromSpec_preimage_self
  let t := p.left.app U s
  have hz' : z ∈ analyticOpen (X Y (U := U)) W := hz
  have hEval := sectionEvaluationOn_pullback_open p U ⟨z,hz'⟩ hz s
  have hTop := sectionEvaluation_eq_top W hW z hz' t
  have hApp : p.left.appLE U ⊤ hW.ge = (Scheme.ΓSpecIso (A (U := U))).inv := by
    change hU.fromSpec.appLE U ⊤ hU.fromSpec_preimage_self.ge = _
    rw [Scheme.Hom.appLE,hU.fromSpec_app_self,Category.assoc,← Functor.map_comp]
    simp
  have h₁ : (X Y (U := U)).left.presheaf.map (homOfLE hW.ge).op t =
      p.left.appLE U ⊤ hW.ge s := rfl
  exact hEval.symm.trans (hTop.trans (congrArg (RegularFunctions.globalEvaluation z)
    (h₁.trans (ConcreteCategory.congr_hom hApp s))))

#print axioms sectionEvaluationOn_fromSpec

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
