import MumfordUpstream.HolomorphicBettiIntegrationNaturality
import OAI.AlgebraicGeometry.Comparison.Betti.IntegrationSheafMap
import OAI.AlgebraicGeometry.Comparison.Betti.Holomorphic.SheafComplex

/-! On each open of a complex manifold, passage from holomorphic
sections to smooth singular sheaves uses integration on its own
intrinsic open manifold. -/

namespace MumfordUpstream.OpenHolomorphicIntegrationSheaf

open CategoryTheory TopologicalSpace Opposite HomologicalComplex
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.ManifoldOpenIntegration
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

attribute [local instance] ComplexCharts.complexManifold_isRealSmooth

variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]

private abbrev C := ModuleCat.{0} ℂ
private abbrev c := ModuleCat.of ℂ ℂ
private abbrev J := Opens.grothendieckTopology M
private abbrev K := Holomorphic.Presheaf.presheafComplex E M
private abbrev S := ManifoldSmoothPresheaf.manifoldSmoothPresheafComplex E M c
private abbrev I := Holomorphic.SheafComplex.inclusionSheafMap E M
private abbrev A := IntegrationSheafMap.integrationSheafMap E M

/-- The unit of holomorphic sheafification followed by integration at
an open is the integral of the original holomorphic section, passed
through the smooth singular sheafification unit. -/
theorem openHolomorphicIntegrationSheaf_component (n : ℕ) (U : Opens M) :
    (toSheafify (J M) ((K E M).X n)).app (op U) ≫ ((I E M ≫ A E M).f n).hom.app (op U) =
      ((Holomorphic.PresheafInclusion.inclusionPresheafCochainMap E M).f n).app (op U) ≫
        (manifoldOpenIntegration E U).f n ≫ (toSheafify (J M) ((S E M).X n)).app (op U) := by
  have h := congrArg (fun a => (a.f n).app (op U))
    (Holomorphic.SheafComplex.inclusionSheafMap_normalization E M)
  change (toSheafify (J M) ((K E M).X n)).app (op U) ≫ ((I E M).f n).hom.app (op U) =
    ((Holomorphic.PresheafInclusion.inclusionPresheafCochainMap E M).f n).app (op U) ≫
      ((Holomorphic.SheafComplex.smoothSheafUnderlyingIso E M).inv.f n).app (op U) at h
  change _ ≫ (((I E M).f n).hom.app (op U) ≫ ((A E M).f n).hom.app (op U)) = _
  rw [← Category.assoc,h,Category.assoc]
  rfl

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
/-- Restriction from continuous to smooth singular cochains commutes
with sheafification at each actual open. -/
theorem openSingularSmoothSheaf_component (n : ℕ) (U : Opens M) :
    (toSheafify (J M)
      (OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf.singularCochainDegreePresheaf c
        (TopCat.of M) n)).app (op U) ≫
      ((SmoothSheafResolution.manifoldSmoothSheafRestriction E M c).f n).hom.app (op U) =
      (ManifoldSmooth.manifoldSmoothCochainRestriction E c U).f n ≫
        (toSheafify (J M) ((S E M).X n)).app (op U) :=
  congrArg (fun a => a.app (op U))
    (SmoothSheafResolution.manifoldSmoothSheafRestriction_unit E M c n)

#print axioms openHolomorphicIntegrationSheaf_component
#print axioms openSingularSmoothSheaf_component

end
end MumfordUpstream.OpenHolomorphicIntegrationSheaf
