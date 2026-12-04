import MumfordUpstream.GaussianUniversalWordSupport
import MumfordUpstream.Mumford1969GaussianResolvedSupport

/-! Compact support transfer on the actual quotient family supplies
the sixteen curve-supported words at the branch chosen by the period map. -/

namespace Mumford.MumfordSquare

open Module
open OAI.AlgebraicGeometry.ComplexMultiplication OAI.AlgebraicGeometry.ComplexMultiplication.CM
open Mumford.Betti Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.CyclicPeriodField
open Mumford.QuaternionHodgeStructure
open Mumford.Coniveau (geometricConiveau)
open Mumford.Mumford1969LeraySupportAssembly
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.GaussianAuxiliaryCurves MumfordUpstream.GaussianWeierstrassGraphComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2350000

private abbrev K := PrimitiveDeckField .gaussian
private abbrev P := gaussianCompactBettiProduct

/-- The precise image bound for compact odd cohomology that the Leray
corrections must verify on each permitted Gaussian branch. -/
def GaussianCompactOddSupportOnCertifiedBranch (restriction : PeriodBranchRestriction) : Prop :=
  ∀ (c : Fin 3 → ℂ) (lambda : ℂ) (x : Fin 5 → ℂ),
    let t := fixedBranchSlice c lambda x
    ∀ (hq : Function.Injective t.points), restriction.certifies t →
    ∃ (Y : GaussianQuotientFamily t.points) (G : GaussianEquivariantTraceGraph t.points hq Y),
    ∀ (proj : Module.End ℚ ((P t.points hq).rationalCohomology 5)),
      (∀ a b, pairing _ 5 5 G.productDimension (proj a) b =
        pairing _ 5 5 G.productDimension a (proj b)) →
      proj.range = Submodule.span ℚ (Set.range
        (fiveFactorCup (gaussianCompactFactor t.points hq) (gaussianCompactFactorProjection t.points hq))) →
      Y.odd.map G.trace ≤ geometricConiveau (P t.points hq) 2 5 ⊔ proj.ker

/-- The degree-five, coniveau-two case of the comparison of niveau and
coniveau, stated for smooth projective fivefolds. -/
def ClassicalDegreeFiveCurveGeneration : Prop :=
  ∀ P : Variety, P.complexDimension = 5 → DegreeFiveCurveGeneration P

variable {E : Type} [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [NumberField K] [NumberField.IsCMField K]
  [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ]
  [FiniteDimensional K E] [Algebra.IsSeparable K E]

theorem classicalGaussianSupports_of_compactOddSupport
    (hE : finrank K E = 3) (m : MarkedPeriod E) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (restriction : PeriodBranchRestriction)
    (kunneth : OrthogonalDegreeOneCurveProjection) (vial : ClassicalDegreeFiveCurveGeneration)
    (hFamily : GaussianCompactOddSupportOnCertifiedBranch restriction) :
    ClassicalGaussianSupports m τ restriction := by
  intro B R c lambda x t hq hCert C f v k _ hPull q L g hL X hX
  obtain ⟨Y,G,hSupport⟩ := hFamily c lambda x hq hCert
  obtain ⟨proj,hProj,hRange,hAdj⟩ := exists_gaussianDegreeOneCurveProjection t.points hq kunneth
  obtain ⟨hFix,hWords⟩ := gaussianMarkedWords_have_compactOddTrace t.points hq Y G m hE τ B R
    q f v k hPull proj hProj hRange hAdj
  obtain ⟨r,F,Z,hZ⟩ := exists_projected_curve_range_of_trace_support G.trace Y.odd proj
    (hSupport proj hAdj hRange) (vial (P t.points hq) (gaussianCompactBettiProduct_dimension t.points hq))
    _ hWords
  exact Or.inr ⟨r,F,Z,proj,proj,hAdj,hFix,hZ⟩

#print axioms classicalGaussianSupports_of_compactOddSupport

end
end Mumford.MumfordSquare
