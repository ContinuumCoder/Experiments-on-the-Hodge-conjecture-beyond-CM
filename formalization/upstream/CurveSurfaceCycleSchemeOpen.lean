import MumfordUpstream.CurveCorrespondenceCoverTrace
import MumfordUpstream.ProjectiveSchemeCycleComparison

/-! # The compact curve action and the native cycle on the genuine scheme open -/

namespace MumfordUpstream.CurveSurfaceCycleSchemeOpen

open CategoryTheory TopologicalSpace AlgebraicGeometry
open Mumford.Betti MumfordUpstream.RelativeSupportPullback
open MumfordUpstream.CurveCorrespondenceCoverTrace MumfordUpstream.ProjectiveSchemeCycleComparison
open MumfordUpstream.FiniteCoverCochainTrace MumfordUpstream.FiniteCoverProjectivePushforward
open MumfordUpstream.BettiPushforwardOpen
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Cycles.Functoriality
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Products.CupCohomology
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev top (T : Variety) := TopCat.of T.analyticSpace
private abbrev points (T : Over Foundations.Scheme.ProjectiveSpace.complexBase) := Betti.Scheme.schemePointSpace T

variable {R X : Variety} (g : R.toOver ⟶ X.toOver) (A : X.toOver.left.Opens)

private abbrev V := schemeAnalyticOpen X.toOver A
private abbrev W := (Opens.map (pointsMap g)).obj (V A)
private abbrev p := inverseImageOpenMap (pointsMap g) (V A)
private abbrev hp := inverseImageOpenMap_isProperMap_of_compact (pointsMap g) (V A)
private abbrev localScheme := openSchemeOver R.toOver (g.left ⁻¹ᵁ A)
private abbrev specInclusion := openSchemeInclusion R.toOver (g.left ⁻¹ᵁ A)

/-- Actual points of the inverse image scheme open, identified with the
actual inverse image of the analytic open. -/
def inverseImagePointIso : points (localScheme g A) ≅ TopCat.of (W g A) :=
  TopCat.isoOfHomeo (openSchemePointHomeomorph R.toOver (g.left ⁻¹ᵁ A))

private theorem inverseImagePointIso_inclusion :
    (inverseImagePointIso g A).hom ≫ (W g A).inclusion' =
      ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPointsFunctor.map (specInclusion g A) := by
  apply TopCat.ext
  intro x
  exact openSchemePointHomeomorph_val R.toOver (g.left ⁻¹ᵁ A) x

variable [IsNoetherian R.toOver.left] [MetrizableSpace R.analyticSpace]
  [IsIntegral (localScheme g A).left] [Smooth (localScheme g A).hom] [IsNoetherian (localScheme g A).left]
  [MetrizableSpace (ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints (localScheme g A))]

private abbrev hdR (d : ℕ) := d + 2 = Foundations.Scheme.TranscendenceDimension.schemeTranscendenceDimension R.toOver.hom

/-- The scheme class of the actual open restriction of the compact cycle,
transported along the native analytic open identification. -/
def restrictedSchemeSurfaceClass (d : ℕ) (hR : hdR (R := R) d) (z : RationalDimensionCycle R 2) :
    Basic.singularCohomology Q (TopCat.of (W g A)) 4 :=
  Functor.singularCohomologyPullback Q (inverseImagePointIso g A).inv 4
    (GradedAbsoluteClass.BundleCycles.schemeGradedAbsoluteCycleClass (localScheme g A) d 2
      (GradedOpenClass.BundleCycles.openOverGraded_codimension (specInclusion g A) d 2 hR)
      (Divisors.LineBundles.Open.GradedOverRestriction.BundleCycles.openOverGradedRestriction (specInclusion g A) d
        (projectiveToSchemeSurfaceCycle R d hR z)))

/-- The native scheme cycle computes the actual restriction of the compact
Betti class, with its original normalization. -/
theorem restrictedSchemeSurfaceClass_eq (d : ℕ) (hR : hdR (R := R) d) (z : RationalDimensionCycle R 2) :
    restrictedSchemeSurfaceClass g A d hR z =
      Functor.singularCohomologyPullback Q (W g A).inclusion' 4 (R.rationalCycleClass 2 z) := by
  let e := inverseImagePointIso g A
  let i := specInclusion g A
  let t : points (localScheme g A) ⟶ top R :=
    ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPointsFunctor.map i
  unfold restrictedSchemeSurfaceClass
  rw [surfaceCycleClass_openRestriction R d i hR z]
  change Functor.singularCohomologyPullback Q e.inv 4
    (Functor.singularCohomologyPullback Q t 4 (R.rationalCycleClass 2 z)) = _
  have ht : e.inv ≫ t = (W g A).inclusion' := calc
    e.inv ≫ t = e.inv ≫ (e.hom ≫ (W g A).inclusion') :=
      congrArg (fun v : points (localScheme g A) ⟶ top R => e.inv ≫ v)
        (inverseImagePointIso_inclusion g A).symm
    _ = (W g A).inclusion' := e.inv_hom_id_assoc _
  have h := Functor.singularCohomologyPullback_comp Q e.inv t 4
  rw [ht] at h
  exact ConcreteCategory.congr_hom h.symm (R.rationalCycleClass 2 z)

#print axioms restrictedSchemeSurfaceClass_eq

section Correspondence

variable {C Y B : Variety} (Z : CurveCorrespondence C Y)
  (F : B.toOver ⟶ Z.product.toOver) (A' : Y.toOver.left.Opens)

private abbrev G := F ≫ Z.second

variable [IsNoetherian B.toOver.left] [MetrizableSpace B.analyticSpace]
  [IsIntegral (localScheme (G Z F) A').left] [Smooth (localScheme (G Z F) A').hom]
  [IsNoetherian (localScheme (G Z F) A').left]
  [MetrizableSpace (ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints (localScheme (G Z F) A'))]

/-- On the smooth open, the literal compact horizontal correspondence
has the same ordinary Betti action as the native restricted scheme cycle. -/
theorem compact_action_eq_scheme_surface_trace [PathConnectedSpace (W (G Z F) A')]
    (hB : B.complexDimension = 5) (hF : IsProper F.left)
    (hl : IsLocalDiffeomorph 𝓘(ℂ, Fin B.complexDimension → ℂ) 𝓘(ℂ, Fin Y.complexDimension → ℂ) ω (p (G Z F) A'))
    (d : ℕ) (hd : hdR (R := B) d) (z : RationalDimensionCycle B 2)
    (hz : Z.cycle = UnitCap.cyclePushforward F hF 2 3 (by simp [Z.productDimension, hB]) z)
    (a : C.rationalCohomology 1) :
    Functor.singularCohomologyPullback Q (V A').inclusion' 5 (Z.forward a) =
      HomologicalComplex.homologyMap (trace (coverOfProperAnalytic (p (G Z F) A') (hp (G Z F) A') hl)) 5
        (singularCohomologyCup (R := ℚ) (TopCat.of (W (G Z F) A')) 1 4
          (Functor.singularCohomologyPullback Q ((W (G Z F) A').inclusion' ≫ pointsMap (F ≫ Z.first)) 1 a)
          (restrictedSchemeSurfaceClass (G Z F) A' d hd z)) := by
  rw [restrictedSchemeSurfaceClass_eq]
  exact compact_action_restrict_eq_cover_trace Z F (V A') hB hF hl z hz a

#print axioms compact_action_eq_scheme_surface_trace

end Correspondence

end

end MumfordUpstream.CurveSurfaceCycleSchemeOpen
