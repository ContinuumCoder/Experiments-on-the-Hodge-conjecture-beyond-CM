import MumfordUpstream.AnalyticCartierChartSectionComparison

/-! An analytic Cartier coefficient chart identifies the literal section modules. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MumfordUpstream.AnalyticOpenModuleRestriction
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 1800000

private def moduleSectionEquiv {S : Type} [Category S] {J : GrothendieckTopology S}
    {O : Sheaf J RingCat.{0}} {M N : SheafOfModules.{0} O} (e : M ≅ N) (U : Sᵒᵖ) :
    M.val.obj U ≃ N.val.obj U where
  toFun := e.hom.val.app U
  invFun := e.inv.val.app U
  left_inv x := ConcreteCategory.congr_hom (congrArg (fun f => f.val.app U) e.hom_inv_id) x
  right_inv x := ConcreteCategory.congr_hom (congrArg (fun f => f.val.app U) e.inv_hom_id) x

variable {Y Z : Over complexBase} [IsIntegral Y.left] [Smooth Y.hom] [IsIntegral Z.left] [Smooth Z.hom]
  (f : Z ⟶ Y) [IsOpenImmersion f.left] {D D' : Scheme.{0}} (i : D ⟶ Y.left) (i' : D' ⟶ Z.left)
  (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i))
  (hI' : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule i'))
  (n : ℕ) (a : (Scheme.Modules.restrictFunctor f.left).obj (cartierLogModule Y i n hI) ≅ cartierLogModule Z i' n hI')

def analyticCartierOpenChartSectionEquiv (B : Opens (schemeComplexPoints Z)) :=
  moduleSectionEquiv (analyticCartierOpenChartIso f i i' n hI hI' a) (op B)

/-- The section identification on an open chart commutes with restrictions. -/
theorem analyticCartierOpenChartSectionEquiv_restrict {B B' : Opens (schemeComplexPoints Z)}
    (v : B' ⟶ B)
    (z : ((analyticOpenModuleRestriction f).obj
      ((StructureMorphism.algebraicModuleHolomorphicAnalytification Y).obj (cartierLogModule Y i n hI))).val.obj (op B)) :
    let e := analyticCartierOpenChartIso f i i' n hI hI' a
    e.hom.val.app (op B')
        (((analyticOpenModuleRestriction f).obj
          ((StructureMorphism.algebraicModuleHolomorphicAnalytification Y).obj (cartierLogModule Y i n hI))).val.map
          v.op z) =
      ((StructureMorphism.algebraicModuleHolomorphicAnalytification Z).obj (cartierLogModule Z i' n hI')).val.map v.op
        (e.hom.val.app (op B) z) :=
  ConcreteCategory.congr_hom ((analyticCartierOpenChartIso f i i' n hI hI' a).hom.val.naturality v.op) z

#print axioms analyticCartierOpenChartSectionEquiv
#print axioms analyticCartierOpenChartSectionEquiv_restrict

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
