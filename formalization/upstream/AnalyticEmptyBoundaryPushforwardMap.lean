import MumfordUpstream.AnalyticEmptyBoundaryOrdinaryCoefficient

/-! The unit-ideal identification commutes with the actual closed
analytic pushforward in the underlying additive sheaves. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

theorem analyticPushforwardEmptyBoundaryRemoval_hom_eq_map
    {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]
    (j : X ⟶ Y) {J : X.left.IdealSheafData}
    (hJ : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule J.subschemeι))
    (h : J = ⊤) (q : ℕ) :
    (analyticPushforwardEmptyBoundaryRemoval j hJ h q).hom =
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (schemeComplexPointsFunctor.map j)).map
        (analyticEmptyBoundaryOrdinaryUnderlying X hJ h q) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro u
  rfl

#print axioms analyticPushforwardEmptyBoundaryRemoval_hom_eq_map

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
