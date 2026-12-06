import MumfordUpstream.AnalyticCartierLogCochain
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.SheafSections

/-! The sheaf differential on a native holomorphic section is its
ordinary holomorphic exterior derivative. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.Analysis.DifferentialForms.Manifold
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

theorem holomorphicSheafSectionIso_d (V : Opens M) (n : ℕ) (w : DeRhamComplex.forms E V n) :
    ((SheafComplex.sheafComplex E M).d n (n+1)).hom.app (op V) ((SheafSections.holomorphicSheafSectionIso E M V n).hom w) =
      (SheafSections.holomorphicSheafSectionIso E M V (n+1)).hom (DeRhamComplex.differential E V n w) := by
  let u := (SheafComplex.complexSheafificationAdjunction M).unit.app (Presheaf.presheafComplex E M)
  have h := u.comm n (n+1)
  have hV := congrArg (fun m => m.app (op V)) h
  have hc := ConcreteCategory.congr_hom hV (show ModuleCat.of ℂ (DeRhamComplex.forms E V n) from w)
  change ((SheafComplex.sheafComplex E M).d n (n+1)).hom.app (op V)
      ((SheafSections.holomorphicSheafSectionIso E M V n).hom w) =
    (SheafSections.holomorphicSheafSectionIso E M V (n+1)).hom
      (((DeRhamComplex.complex E V).d n (n+1)) w) at hc
  rw [DeRhamComplex.complex_d] at hc
  exact hc

variable {X Y : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
  [IsIntegral Y.left] [Smooth Y.hom] (j : X ⟶ Y) [IsOpenImmersion j.left]

private abbrev J (V : Opens (schemeComplexPoints Y)) :=
  ModulePushforwardSquare.analyticSchemePreimageOpen j V
private abbrev N := RegularSmoothness.NativeModel X
private abbrev H := analyticOpenHolomorphicCochains j

theorem analyticOpenHolomorphicCochains_d_readout (V : Opens (schemeComplexPoints Y))
    (n : ℕ) (w : DeRhamComplex.forms (N (X := X)) (J j V) n) :
    ((H j).d n (n+1)).hom.app (op V)
        ((SheafSections.holomorphicSheafSectionIso (N (X := X)) (schemeComplexPoints X) (J j V) n).hom w) =
      (SheafSections.holomorphicSheafSectionIso (N (X := X)) (schemeComplexPoints X) (J j V) (n+1)).hom
        (DeRhamComplex.differential (N (X := X)) (J j V) n w) :=
  holomorphicSheafSectionIso_d (J j V) n w

#print axioms analyticOpenHolomorphicCochains_d_readout

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
