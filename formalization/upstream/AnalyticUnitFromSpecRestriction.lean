import MumfordUpstream.AffineFromSpecRestrictionUnit
import MumfordUpstream.AnalyticRestrictUnitOnOpen
import MumfordUpstream.AnalyticFiniteFreeStalkImage

/-! The literal algebraic generator on an affine chart and its
analytic image are compared using the same restriction units. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open MumfordUpstream.AnalyticOpenModuleRestriction MumfordUpstream.HolomorphicFreeModuleGenerators
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

private abbrev L (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  StructureMorphism.algebraicModuleHolomorphicAnalytification Z

theorem analyticUnitOnZariskiOpen_eq_unitSectionOn_top (X : Over complexBase)
    [IsIntegral X.left] [Smooth X.hom] (M : X.left.Modules) (W : X.left.Opens) (h : W = ⊤)
    (V : Opens (schemeComplexPoints X)) (hV : V ≤ Open.AffineIsoEvaluation.analyticOpen X W)
    (w : M.val.obj (op W)) :
    analyticUnitOnZariskiOpen X W V hV w =
      analyticUnitSectionOn X V (M.val.map (eqToHom (congrArg op h)) w) := by
  subst W
  rw [eqToHom_refl]
  let P := M.presheaf
  have hw : M.val.map (𝟙 (op (⊤ : X.left.Opens))) w = w :=
    ConcreteCategory.congr_hom (P.map_id (op (⊤ : X.left.Opens))) w
  rw [hw]
  rfl

variable (Y : Over complexBase) [IsIntegral Y.left] [Smooth Y.hom]
  {U : Y.left.Opens} (hU : IsAffineOpen U)

private abbrev X := affineComplexScheme Γ(Y.left,U)
private abbrev f := overAffineFromSpec Y hU

variable [IsIntegral (X Y (U := U)).left] [Smooth (X Y (U := U)).hom]

private abbrev OP (Z : Over complexBase) (W : Z.left.Opens) := Open.AffineIsoEvaluation.analyticOpen Z W
private abbrev W := (f Y hU).left ⁻¹ᵁ U
private abbrev hW : W Y hU = ⊤ := hU.fromSpec_preimage_self

theorem analytificationRestrictIso_apply_affineUnit_onImage (M : Y.left.Modules)
    (V : Opens (schemeComplexPoints (X Y (U := U))))
    (hV : (openImageFunctor (f Y hU)).obj V ≤ OP Y U) (z : M.val.obj (op U)) :
    ((analytificationRestrictIso (f Y hU)).hom.app M).val.app (op V)
        (analyticUnitOnZariskiOpen Y U ((openImageFunctor (f Y hU)).obj V) hV z) =
      analyticUnitSectionOn (X Y (U := U)) V ((fromSpecModuleSectionsEquiv hU M).symm z) := by
  let M' := M.restrict (f Y hU).left
  let w := ((Scheme.Modules.restrictAdjunction (f Y hU).left).unit.app M).val.app (op U) z
  have hV' : V ≤ OP (X Y (U := U)) (W Y hU) := by
    rw [hW]
    exact le_top
  have h₁ := analytificationRestrictIso_apply_unitOnOpenImage (f Y hU) M U V hV' z
  have h₂ := analyticUnitOnZariskiOpen_eq_unitSectionOn_top (X Y (U := U)) M'
    (W Y hU) (hW Y hU) V hV' w
  have hu := fromSpecModuleSectionsEquiv_symm_eq_restrictionUnit hU M z
  exact h₁.trans (h₂.trans (congrArg (analyticUnitSectionOn (X Y (U := U)) V) hu.symm))

#print axioms analytificationRestrictIso_apply_affineUnit_onImage

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
