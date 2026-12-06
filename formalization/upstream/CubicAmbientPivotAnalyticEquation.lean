import MumfordUpstream.CubicOriginalPivotDoublePole
import MumfordUpstream.CubicAmbientNativeHolomorphic
import MumfordUpstream.CubicPivotAlgebraicAnalyticEquation
import MumfordUpstream.AffineTopOpenEvaluation

/-! The actual algebraic Cartier section of each affine ambient chart is
the analytic cubic defining function divided by its fixed scalar. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory AlgebraicGeometry MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicDivisorCharts CubicCompactPivotChart
open CubicRelativePurity Mumford.Cubic
open CubicAlgebraicAnalyticEquations (witnessCoefficients)
open OAI.AlgebraicGeometry.Comparison.Betti Open
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open MumfordUpstream.AffineTopOpenEvaluation
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

private abbrev X := compactAmbientSchemeOver
private abbrev A (p : Fin 5) := CommAlgCat.of ℂ (PivotRing p)
private abbrev U (a : AmbientChartIndex) : X.left.Opens := ambientPivotChart a.1 a.2 ''ᵁ ⊤

private def pivotOver (a : AmbientChartIndex) : affineSchemeOver ℂ (A a.2) ⟶ X :=
  Over.homMk (ambientPivotChart a.1 a.2) (ambientPivotChart_over a.1 a.2)

local instance pivotOver_open (a : AmbientChartIndex) : IsOpenImmersion (pivotOver a).left :=
  inferInstanceAs (IsOpenImmersion (ambientPivotChart a.1 a.2))

private def pivotAlgEvaluation (p : Fin 5) (x : AmbientModel) : affineComplexPoints (A p) :=
  (MvPolynomial.aeval (pivotCoordinates p (modelToPatch p x))).comp (pivotFlatten p).symm.toAlgHom

private theorem pivotAlgEvaluation_toRingHom (p : Fin 5) (x : AmbientModel) :
    (pivotAlgEvaluation p x).toRingHom = pivotEvaluation p (pivotCoordinates p (modelToPatch p x)) := by
  let y := pivotCoordinates p (modelToPatch p x)
  have h := congrArg (fun f => f.comp (pivotFlatten p).symm.toRingHom) (eval_pivotFlatten p y)
  have he : (pivotFlatten p).toRingHom.comp (pivotFlatten p).symm.toRingHom = RingHom.id _ :=
    RingHom.ext (pivotFlatten p).apply_symm_apply
  rw [RingHom.comp_assoc,he,RingHom.comp_id] at h
  exact h.symm

private theorem pivotAlgEvaluation_inChart (p : Fin 5) (x : AmbientModel) :
    (pivotAlgEvaluation p x).toRingHom = ambientPivotEvaluation p x := by
  rw [pivotAlgEvaluation_toRingHom]
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [pivotEvaluation,ambientPivotEvaluation,RingHom.comp_apply,MvPolynomial.map_C,eval_C,eval₂Hom_C]
    rfl
  · intro i
    rw [pivotEvaluation,ambientPivotEvaluation,RingHom.comp_apply,MvPolynomial.map_X,eval_X,eval₂Hom_X']
    change pivotCoordinates p (modelToPatch p x) (some i) = (fibreNormalized p (modelToPatch p x)).val i.val
    simp [pivotCoordinates,fibreNormalized,dehomogenizedLift,i.property]

def ambientPivotAnalyticOpenMap (a : AmbientChartIndex) (x : AmbientModel) :
    AffineIsoEvaluation.analyticOpen X (U a) :=
  affineImagePoint (A a.2) (pivotOver a) (pivotAlgEvaluation a.2 x)

theorem ambientPivotAnalyticOpenMap_val (a : AmbientChartIndex) (x : AmbientModel) :
    (ambientPivotAnalyticOpenMap a x).val = compactAmbientPointHomeomorph (ambientChartParametrization a x) := by
  apply Over.OverMorphism.ext
  change (ambientPivotAnalyticOpenMap a x).val.left =
    (compactAmbientPointHomeomorph (CubicRelativePurity.projectivePatchMap a.1 a.2 (modelToPatch a.2 x))).left
  rw [compactAmbientPointHomeomorph_pivot]
  change Spec.map (CommRingCat.ofHom (pivotAlgEvaluation a.2 x).toRingHom) ≫ ambientPivotChart a.1 a.2 = _
  rw [pivotAlgEvaluation_toRingHom]
  rfl

theorem ambientPivotAnalyticOpenMap_contMDiff (a : AmbientChartIndex) :
    ContMDiff 𝓘(ℂ,AmbientModel) 𝓘(ℂ,RegularSmoothness.NativeModel X) ∞ (ambientPivotAnalyticOpenMap a) := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  have h : Subtype.val ∘ ambientPivotAnalyticOpenMap a = compactAmbientPointHomeomorph ∘ ambientChartParametrization a :=
    funext (ambientPivotAnalyticOpenMap_val a)
  rw [h]
  exact (compactAmbientPointHomeomorph_contMDiff.of_le le_top).comp (ambientChartParametrization_contMDiff a)

theorem ambientPivotAnalyticOpenMap_definingFunction (a : AmbientChartIndex) (x : AmbientModel) :
    ambientDefiningFunction a x = (150 : ℂ) *
      AffineIsoEvaluation.sectionEvaluationOn X (U a) (originalPivotLocalEquation a.1 a.2)
        (ambientPivotAnalyticOpenMap a x) := by
  have h := sectionEvaluationOn_affineImage (A a.2) (pivotOver a) (pivotAlgEvaluation a.2 x)
    (originalPivotLocalEquation a.1 a.2)
  let e := ((ambientPivotChart a.1 a.2).appIso ⊤).commRingCatIsoToRingEquiv.trans
    (Scheme.ΓSpecIso (.of (PivotRing a.2))).commRingCatIsoToRingEquiv
  change AffineIsoEvaluation.sectionEvaluationOn X (U a) (originalPivotLocalEquation a.1 a.2)
      (ambientPivotAnalyticOpenMap a x) = (pivotAlgEvaluation a.2 x) (e (e.symm (pivotEquation witnessCoefficients a.1 a.2))) at h
  rw [e.apply_symm_apply] at h
  change _ = (pivotAlgEvaluation a.2 x).toRingHom (pivotEquation witnessCoefficients a.1 a.2) at h
  rw [pivotAlgEvaluation_inChart] at h
  exact (ambientDefiningFunction_eq_pivotEvaluation a.1 a.2 x).trans (congrArg (fun s : ℂ => (150 : ℂ)*s) h.symm)

#print axioms ambientPivotAnalyticOpenMap_val
#print axioms ambientPivotAnalyticOpenMap_definingFunction

end
end MumfordUpstream.CubicAmbientTopology
