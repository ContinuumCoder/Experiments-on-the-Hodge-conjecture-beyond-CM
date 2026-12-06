import MumfordUpstream.GaussianHilbertSheet
import MumfordUpstream.GaussianMarkedAnalyticFibre

/-! A specified analytic sheet of a completed Hilbert multisection over
a finite parameter has a representative on the original Hilbert curve. -/

namespace MumfordUpstream.CurveProjectiveHilbertFamilies

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Mumford.Betti
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.GaussianWeierstrassGraphComparison
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.HilbertScheme.Presentations
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

private abbrev A := Spec (.of ℂ[X])

variable {X : Over A} {P : Polynomial ℚ} {B : Has.Core.ProjectivePresentation X}
  (H : ProjectiveHilbertFamily B P) (G : H.Components)
  (R : IrreducibleCloseds (reducedSupportScheme (H.componentSupport G))) (g : ℂ[X])

private abbrev U := hilbertMultisectionSource H G R (PrimeSpectrum.basicOpen g)
private abbrev ν := hilbertMultisectionMap H G R (PrimeSpectrum.basicOpen g)
private abbrev k := hilbertCoverBaseInclusion (PrimeSpectrum.basicOpen g)

theorem exists_hilbertSelectedSheet
    (D : CompletedHilbertMultisection (ν H G R g) (k g) g) (hg : g ≠ 0)
    (c : ℂ) (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈
      (gaussianPrincipalParameterOpen g).opensRange)
    (z : (D.cover hg).openCurve) (hz : (D.cover hg).ν z = gaussianAnalyticFibreParameter g c hc) :
    ∃ t : schemeComplexPoints (U H G R g),
      schemeComplexPoints.map D.immersion t = z.val ∧
      schemeComplexPoints.map D.parameter (schemeComplexPoints.map D.immersion t) =
        finiteParameterPoint c := by
  have hz' : schemeComplexPoints.map D.parameter z.val = finiteParameterPoint c :=
    congrArg (fun s : TopCat.of (gaussianPrincipalAnalyticParameter g) => s.val) hz
  have hs : schemeComplexPoints.map D.parameter z.val ∈ gaussianPrincipalAnalyticParameter g :=
    hz'.symm ▸ nativeFibreParameter_mem_principal g (finiteParameterPoint c) hc
  obtain ⟨t,ht⟩ := @exists_hilbertMultisectionPoint_of_principal X P B H G R g D z.val hs
  exact ⟨t,ht,(congrArg (schemeComplexPoints.map D.parameter) ht).trans hz'⟩

#print axioms exists_hilbertSelectedSheet

end
end MumfordUpstream.CurveProjectiveHilbertFamilies
