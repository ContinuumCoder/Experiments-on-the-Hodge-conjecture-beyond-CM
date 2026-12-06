import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.ModulePushforwardSquare
import OAI.AlgebraicGeometry.Comparison.Betti.Analytification.Term

/-! Transpose the algebraic restriction of a sheaf of forms to the actual
analytic direct image on the pole complement. The transposition uses the
ringed analytification square with the genuine complement immersion. -/

namespace MumfordUpstream.AnalyticPoleComplementMap

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {U Y : Over complexBase} [IsIntegral U.left] [Smooth U.hom]
  [IsIntegral Y.left] [Smooth Y.hom] (j : U ⟶ Y) (L : Y.left.Modules) (q : ℕ)

private abbrev J := ModulePushforwardSquare.analyticHolomorphicModulePushforward j
private abbrev Ω := AnalytifiedForm.analyticHolomorphicFormModuleSheaf U q
private abbrev Ωₐ := Exterior.ModuleSheaf.exteriorFormsModuleSheaf U q
private abbrev π := StructureMorphism.holomorphicModuleDirectImage Y

private def holomorphicFormUnit : Ωₐ (U := U) q ⟶
    (StructureMorphism.holomorphicModuleDirectImage U).obj (Ω (U := U) q) :=
  (StructureMorphism.holomorphicModuleAnalytificationAdjunction U).unit.app (Ωₐ (U := U) q) ≫
    (StructureMorphism.holomorphicModuleDirectImage U).map
      (Analytification.Term.analytifiedExteriorHolomorphicIso U q).hom

private def poleComplementComparisonRight
    (r : L ⟶ (Scheme.Modules.pushforward j.left).obj (Ωₐ (U := U) q)) :
    L ⟶ (π (Y := Y)).obj ((J j).obj (Ω (U := U) q)) :=
  r ≫ (Scheme.Modules.pushforward j.left).map (holomorphicFormUnit (U := U) q) ≫
    (ModulePushforwardSquare.holomorphicModulePushforwardSquareIso j).hom.app (Ω (U := U) q)

/-- Analytic realization on the actual complement of the algebraic
restriction arrow of a coefficient sheaf. -/
def analyticPoleComplementMap
    (r : L ⟶ (Scheme.Modules.pushforward j.left).obj (Ωₐ (U := U) q)) :
    (StructureMorphism.algebraicModuleHolomorphicAnalytification Y).obj L ⟶
      (J j).obj (Ω (U := U) q) :=
  ((StructureMorphism.holomorphicModuleAnalytificationAdjunction Y).homEquiv L _).symm
    (poleComplementComparisonRight j L q r)

/-- After the genuine analytification unit, the realized map is the
ordinary algebraic-to-holomorphic map applied on the complement. -/
theorem analyticPoleComplementMap_normalization
    (r : L ⟶ (Scheme.Modules.pushforward j.left).obj (Ωₐ (U := U) q)) :
    (StructureMorphism.holomorphicModuleAnalytificationAdjunction Y).unit.app L ≫
      (π (Y := Y)).map (analyticPoleComplementMap j L q r) =
    r ≫ (Scheme.Modules.pushforward j.left).map (holomorphicFormUnit (U := U) q) ≫
      (ModulePushforwardSquare.holomorphicModulePushforwardSquareIso j).hom.app (Ω (U := U) q) := by
  let A := StructureMorphism.holomorphicModuleAnalytificationAdjunction Y
  let M := (J j).obj (Ω (U := U) q)
  let a := analyticPoleComplementMap j L q r
  exact (A.homEquiv_unit L M a).symm.trans ((A.homEquiv L M).apply_symm_apply _)

#print axioms analyticPoleComplementMap_normalization

theorem analyticPoleComplementMap_naturality_source {L' : Y.left.Modules}
    (f : L' ⟶ L) (r : L ⟶ (Scheme.Modules.pushforward j.left).obj (Ωₐ (U := U) q)) :
    (StructureMorphism.algebraicModuleHolomorphicAnalytification Y).map f ≫ analyticPoleComplementMap j L q r =
      analyticPoleComplementMap j L' q (f ≫ r) := by
  let A := StructureMorphism.holomorphicModuleAnalytificationAdjunction Y
  change (StructureMorphism.algebraicModuleHolomorphicAnalytification Y).map f ≫
    (A.homEquiv L _).symm (poleComplementComparisonRight j L q r) =
    (A.homEquiv L' _).symm (poleComplementComparisonRight j L' q (f ≫ r))
  rw [← A.homEquiv_naturality_left_symm]
  congr 1

#print axioms analyticPoleComplementMap_naturality_source

end
end MumfordUpstream.AnalyticPoleComplementMap
