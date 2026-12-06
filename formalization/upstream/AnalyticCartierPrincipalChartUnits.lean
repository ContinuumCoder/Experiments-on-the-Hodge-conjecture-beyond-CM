import MumfordUpstream.AnalyticUnitFromSpecRestriction
import MumfordUpstream.AnalyticCartierChartSectionEquivalence
import MumfordUpstream.CartierPrincipalOpenSectionIso

/-! The normalized affine Cartier section comparison carries each
actual log numerator to the same analytified algebraic generator. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace KaehlerDifferential Module
open Mumford.Cubic
open MumfordUpstream.AnalyticOpenModuleRestriction MumfordUpstream.HolomorphicFreeModuleGenerators
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open OAI.AlgebraicGeometry.SheafCohomology.Projective

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

variable {Y : Over complexBase} [IsIntegral Y.left] [Smooth Y.hom]
  {I : Y.left.IdealSheafData} (U : AffineLogDifferentialChart Y I)
  (hI : Invertible.Scheme.Modules.IsInvertible (SchemeIdealModule.BundleCycles.schemeIdealModule I.subschemeι))

private abbrev A := Γ(Y.left,U.U.1)
local instance principalUnitCoordinateAlgebra : Algebra ℂ (A U) := specSectionScalarAlgebra Y.hom U.U.1
local instance principalUnitFreeDifferentials : Module.Free (A U) Ω[(A U)⁄ℂ] := Module.Free.of_basis U.frame
private abbrev X := affineComplexScheme (A U)
private abbrev f := overAffineFromSpec Y U.U.2
private abbrev i := affineDivisorSchemeInclusion (A U) U.t

variable [IsIntegral (X U).left] [Smooth (X U).hom]

private abbrev L (Z : Over complexBase) [IsIntegral Z.left] [Smooth Z.hom] :=
  StructureMorphism.algebraicModuleHolomorphicAnalytification Z
private abbrev h' := affineDivisorSchemeInclusion_invertible (A U) U.t U.regular
private abbrev s (q : ℕ) := cartierPrincipalOpenSectionIso U hI q

theorem analyticCartierOpenChartSectionEquiv_principalUnit
    (q : ℕ) (V : Opens (schemeComplexPoints (X U)))
    (hV : (openImageFunctor (f U)).obj V ≤ Open.AffineIsoEvaluation.analyticOpen Y U.U.1)
    (w : logNumeratorLattice (K := ℂ) q U.t) :
    analyticCartierOpenChartSectionEquiv (f U) I.subschemeι (i U) hI (h' U) q (s U hI q) V
        (analyticUnitOnZariskiOpen Y U.U.1 ((openImageFunctor (f U)).obj V) hV (U.sections hI q w)) =
      analyticUnitSectionOn (X U) V (affineLogNumeratorSection (A U) q U.t U.regular w) := by
  let a := U.sections hI q w
  let M := cartierLogModule Y I.subschemeι q hI
  let c := (analytificationRestrictIso (f U)).hom.app M
  let v := (s U hI q).hom
  let h₁ := analytificationRestrictIso_apply_affineUnit_onImage Y U.U.2 M V hV a
  let m := (fromSpecModuleSectionsEquiv U.U.2 M).symm a
  let h₂ := analyticUnitSectionOn_naturality (X U) v V m
  let h₃ := cartierPrincipalOpenSectionIso_top U hI q w
  change ((L (X U)).map v).val.app (op V)
    (c.val.app (op V) (analyticUnitOnZariskiOpen Y U.U.1 ((openImageFunctor (f U)).obj V) hV a)) = _
  exact (congrArg (fun x => ((L (X U)).map v).val.app (op V) x) h₁).trans
    (h₂.trans (congrArg (analyticUnitSectionOn (X U) V) h₃))

#print axioms analyticCartierOpenChartSectionEquiv_principalUnit

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
