import MumfordUpstream.AnalyticCartierResidueUnit
import MumfordUpstream.AffineCrossingMeridianResidueSection

/-! The residue of the realized algebraic meridian is the realized
ordinary unit on the strict divisor. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Mumford.Cubic MumfordUpstream.CubicProjectiveExteriorSections
open MumfordUpstream.HolomorphicFreeModuleGenerators MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5900000
set_option maxRecDepth 14000

attribute [local instance] CartierCrossingSectionChart.finiteIndex CartierCrossingSectionChart.orderIndex

variable {Y : Over complexBase} [IsIntegral Y.left] [Smooth Y.hom]
  {D : Scheme.{0}} {i : D ⟶ Y.left} [IsClosedImmersion i] {E : Y.left.IdealSheafData}
  [IsIntegral D] [Smooth (i ≫ Y.hom)]

private abbrev Inv {Z : Scheme.{0}} (J : Z.IdealSheafData) :=
  Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule J.subschemeι)
private abbrev X := Over.mk (i ≫ Y.hom)
private abbrev f : X (i := i) ⟶ Y := Over.homMk i
local instance meridianStrictIntegral : IsIntegral (X (i := i)).left := inferInstanceAs (IsIntegral D)
local instance meridianStrictSmooth : Smooth (X (i := i)).hom := inferInstanceAs (Smooth (i ≫ Y.hom))
local instance meridianStrictClosed : IsClosedImmersion (f (i := i)).left := inferInstanceAs (IsClosedImmersion i)

variable (hT : Inv (i.ker * E)) (hD : Inv (E.comap i))
  (hBasis : Opens.IsBasis (Set.range (CartierResidueChart.openSet (Y := Y) (i := i) (E := E))))
  (hE : Inv E)
  (hAdditional : Opens.IsBasis (Set.range (fun U : AdditionalDivisorChart Y E i.ker => U.U.1)))

theorem analyticCartierResidueSequenceOnStrict_apply_meridian
    (Z : CartierCrossingSectionChart Y i E)
    (V : Opens (schemeComplexPoints Y)) (hV : V ≤ Open.AffineIsoEvaluation.analyticOpen Y Z.U.1)
    (u : Γ((X (i := i)).left,i ⁻¹ᵁ Z.U.1)ˣ)
    (hu : closedSectionAlgebraMap Y i Z.U.1 Z.c.t = (u : Γ((X (i := i)).left,i ⁻¹ᵁ Z.U.1))) :
    (analyticCartierResidueSequenceOnStrict hT hD 0 hBasis hE hAdditional).g.val.app (op V)
      (analyticUnitOnZariskiOpen Y Z.U.1 V hV
        (Z.additional.total.sections hT 1 (nativeLogMeridian (Z.c.g*Z.c.t)))) =
      analyticUnitOnZariskiOpen (X (i := i)) (i ⁻¹ᵁ Z.U.1) (preimageOpen (f (i := i)) V)
        (preimageOpen_le_analyticOpen Y (f (i := i)) Z.U.1 V hV)
        ((regularToCartierLogModule (X (i := i)) (E.comap i).subschemeι 0 hD).val.app (op (i ⁻¹ᵁ Z.U.1))
          (nativeExteriorSection (X (i := i)) 0 (i ⁻¹ᵁ Z.U.1) (closedMeridianUnit Y i Z.U))) := by
  let w := nativeLogMeridian (Z.c.g*Z.c.t)
  rw [analyticCartierResidueSequenceOnStrict_apply_unitOnZariskiOpen]
  apply congrArg (analyticUnitOnZariskiOpen (X (i := i)) (i ⁻¹ᵁ Z.U.1) (preimageOpen (f (i := i)) V)
    (preimageOpen_le_analyticOpen Y (f (i := i)) Z.U.1 V hV))
  exact (cartierResidueSheafMap_app hT hD 0 hBasis (Sum.inl Z) _).trans
    ((Z.residue_apply hT hD 0 w).trans
      (affineClosedResidueSection_meridian_of_isUnit Y i Z.U Z.c Z.g_conormal E Z.t_principal hD u hu))

#print axioms analyticCartierResidueSequenceOnStrict_apply_meridian

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
