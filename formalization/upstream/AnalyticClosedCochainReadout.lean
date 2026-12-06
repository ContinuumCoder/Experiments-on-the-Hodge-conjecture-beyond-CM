import MumfordUpstream.AnalyticCartierOrdinaryInclusion
import MumfordUpstream.HolomorphicSectionDifferentialReadout
import MumfordUpstream.AnalyticClosedChartOpen

/-! Evaluate the ordinary closed divisor cochain differential on its
holomorphic forms over the actual closed preimage open. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open MumfordUpstream.NativeHolomorphicExteriorPullback
open OAI.AlgebraicGeometry.Comparison.Betti OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.Analysis.DifferentialForms.Manifold

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1950000

variable {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
  [IsIntegral Y.left] [Smooth Y.hom] (f : X ⟶ Y)
  (B : Opens (schemeComplexPoints Y))

private abbrev E := RegularSmoothness.NativeModel X
private abbrev P := TopCat.Sheaf.pushforward AddCommGrpCat.{0} (schemeComplexPointsFunctor.map f)
local instance closedCochainReadoutPushZero : (P f).PreservesZeroMorphisms := ⟨by intros; rfl⟩

abbrev analyticClosedHolomorphicCochains :=
  ((P f).mapHomologicalComplex (.up ℕ)).obj (analyticOrdinaryHolomorphicCochains X)

abbrev analyticClosedHolomorphicSections (q : ℕ) :=
  SheafSections.holomorphicSheafSectionIso (E (X := X)) (schemeComplexPoints X) (preimageOpen f B) q

theorem analyticClosedHolomorphicCochains_d_readout (q : ℕ)
    (a : DeRhamComplex.forms (E (X := X)) (preimageOpen f B) q) :
    ((analyticClosedHolomorphicCochains f).d q (q+1)).hom.app (op B)
        ((analyticClosedHolomorphicSections f B q).hom a) =
    (analyticClosedHolomorphicSections f B (q+1)).hom
      (DeRhamComplex.differential (E (X := X)) (preimageOpen f B) q a) :=
  holomorphicSheafSectionIso_d (preimageOpen f B) q a

theorem analyticClosedHolomorphicForms_ext_empty (q : ℕ)
    [IsEmpty (preimageOpen f B)] (a b : DeRhamComplex.forms (E (X := X)) (preimageOpen f B) q) :
    a = b := by
  apply HolomorphicPullback.inclusion_injective q
  apply Algebra.SmoothManifoldForm.ext
  intro x
  exact isEmptyElim x

#print axioms analyticClosedHolomorphicCochains_d_readout
#print axioms analyticClosedHolomorphicForms_ext_empty

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
