import MumfordUpstream.GaussianCompactSurfaceProjection
import MumfordUpstream.CurveCompactActionAnalyticOpen
import MumfordUpstream.CurveCompactSurfaceActionNormalization
import MumfordUpstream.GaussianRestrictedSchemePoints

/-! A compact algebraic surface correspondence over the constructed
Hilbert cover induces the precise derived action used for Leray correction. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory TopologicalSpace Polynomial AlgebraicGeometry
open Mumford.Betti Mumford.Cubic Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CurveFiniteSurfaceLeray
open MumfordUpstream.CurveCompactActionAnalyticOpen MumfordUpstream.CurveCompactSurfaceActionNormalization
open MumfordUpstream.CurveFamilyDerivedAction MumfordUpstream.RelativeSupportPullback MumfordUpstream.BettiPushforwardOpen
open MumfordUpstream.FiniteCoverProjectivePushforward MumfordUpstream.FiniteCoverCochainTrace
open MumfordUpstream.RationalBettiOpenRestriction Mumford.CurveFiberStalk
open Mumford.DerivedOpenSupport
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Cycles.Functoriality
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.Representatives
open OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

private abbrev P := compactPeriodParameterLine
private abbrev CS := Over Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev Q := ModuleCat.of ℚ ℚ
local instance gaussianCompactSurfaceDerivedSheaves (S : TopCat.{0}) :
    HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X]) (hg : g ≠ 0)
  {U V : CS} {r : U ⟶ V} {a : V ⟶ P} (D : CompletedHilbertMultisection r a g)
  {R : Variety} (Z : CurveCorrespondence D.E Y.W) (F : R.toOver ⟶ Z.product.toOver)
  (hk : (F ≫ Z.first) ≫ D.parameter = (F ≫ Z.second) ≫ Y.parameter)

private abbrev C := D.cover hg
private abbrev W := schemeComplexPointsFunctor.obj Y.W.toOver
private abbrev A := Y.parameter.left ⁻¹ᵁ (gaussianPrincipalParameterOpen g).opensRange
private abbrev Bop := openSchemeOver R.toOver ((F ≫ Z.second).left ⁻¹ᵁ A Y g)
private abbrev Xop := gaussianPrincipalTotalOpen Y g
private abbrev X := TopCat.of (Xop Y g)
private abbrev f := gaussianPrincipalRestrictedMap Y g
private abbrev T := (Opens.map (pointsMap (F ≫ Z.second))).obj (Xop Y g)
private abbrev p₀ := inverseImageOpenMap (pointsMap (F ≫ Z.second)) (Xop Y g)
private abbrev hp := inverseImageOpenMap_isProperMap_of_compact (pointsMap (F ≫ Z.second)) (Xop Y g)
private abbrev q := gaussianCompactSurfaceProjection Y g hg D (F ≫ Z.first) (F ≫ Z.second) hk
private abbrev ν := (C g hg D).ν
private abbrev hν := gaussianCompactSurfaceProjection_over Y g hg D (F ≫ Z.first) (F ≫ Z.second) hk
private abbrev eX := gaussianPrincipalTotalOpen_eq_schemeAnalyticOpen Y g
private abbrev J := injectiveResolution (constantRationalSheaf (W Y))

variable [hnG : Nonempty ((F ≫ Z.second).left ⁻¹ᵁ A Y g)]
  [hfinG : IsFinite ((F ≫ Z.second).left ∣_ A Y g)] [hetG : Etale ((F ≫ Z.second).left ∣_ A Y g)]
  [IsNoetherian R.toOver.left] [MetrizableSpace R.analyticSpace]
  [IsIntegral (Bop Y g D Z F).left] [Smooth (Bop Y g D Z F).hom] [IsNoetherian (Bop Y g D Z F).left]
  [MetrizableSpace (schemeComplexPoints (Bop Y g D Z F))]

private abbrev hl := @projection_isLocalDiffeomorph _ _ _ Z F (A Y g) (Xop Y g) (eX Y g) hnG hfinG hetG
private abbrev hd (n : ℕ) := n + 2 = Foundations.Scheme.TranscendenceDimension.schemeTranscendenceDimension R.toOver.hom

variable [LocallyPathConnectedSpace (W Y)] [StronglyLocallyContractibleSpace (W Y)] [MetrizableSpace (W Y)]
  [hXL : LocallyPathConnectedSpace (Xop Y g)] [hXS : StronglyLocallyContractibleSpace (Xop Y g)]
  [hXM : MetrizableSpace (Xop Y g)]
  [LocallyPathConnectedSpace (C g hg D).openCurve] [StronglyLocallyContractibleSpace (C g hg D).openCurve]
  [MetrizableSpace (C g hg D).openCurve]
  [LocallyPathConnectedSpace (C g hg D).compactCurve] [StronglyLocallyContractibleSpace (C g hg D).compactCurve]
  [MetrizableSpace (C g hg D).compactCurve]
  (IX : InjectiveResolution (constantRationalSheaf (X Y g)))
  (IC : InjectiveResolution (constantRationalSheaf (C g hg D).openCurve))
  (IB : InjectiveResolution (constantRationalSheaf (C g hg D).compactCurve))

abbrev gaussianCompactSurfaceCocycle (n : ℕ) (hn : hd (R := R) n) (z : RationalDimensionCycle R 2) :=
  surfaceRepresentative Z F (A Y g) (Xop Y g) (eX Y g) n hn z

variable [PathConnectedSpace (T Y g D Z F)]

private abbrev cover := coverOfProperAnalytic (p₀ Y g D Z F) (hp Y g D Z F) (hl Y g D Z F)

/-- The relative cycle, the finite projection, and both source and
target comparisons use the original compact geometric maps. -/
def gaussianCompactSurfaceDerivedAction (n : ℕ) (hn : hd (R := R) n) (z : RationalDimensionCycle R 2) :
    (directImageConstant (C g hg D).ν)⟦(-4 : ℤ)⟧ ⟶ directImageConstant (f Y g) := by
  let γ := gaussianCompactSurfaceCocycle Y g D Z F n hn z
  exact @actionDerived _ (X Y g) _ _ _ (cover Y g D Z F) (f Y g) (q Y g hg D Z F hk) (ν g hg D)
    (hν Y g hg D Z F hk) γ.val inferInstance inferInstance inferInstance hXL hXS hXM
    ((mem_cochainCocycles_iff _ _ _).mp γ.property) IC IX

private abbrev B := totalBettiSheafIso (C g hg D).νbar IB 1

/-- The lift from sheaf cohomology of the compact curve is the canonical
comparison used to apply its compact algebraic correspondence. -/
def gaussianCompactSurfaceCurveComparison : (C g hg D).cohomology →ₗ[ℚ] D.E.rationalCohomology 1 :=
  (B g hg D IB).inv.hom

private def compactTraceComparison (a : D.E.rationalCohomology 1) :
    rationalSheafCohomology (X Y g) 5 (constantRationalSheaf (X Y g)) :=
  let y : Basic.singularCohomology Q (W Y) 5 := Z.forward a
  restrictCohomology (Xop Y g).inclusion' (Xop Y g).isOpenEmbedding 5 ((compactBettiSheafIso (J Y) 5).hom y)

include IX IC IB in
theorem gaussianCompactSurfaceAction_eq_compactCorrespondence
    (hR : R.complexDimension = 5) (hF : IsProper F.left)
    (n : ℕ) (hn : hd (R := R) n) (z : RationalDimensionCycle R 2)
    (hz : Z.cycle = UnitCap.cyclePushforward F hF 2 3 (by simp [Z.productDimension,hR]) z)
    (x : (C g hg D).cohomology) :
    compactSurfaceCoverAction (gaussianAnalyticParameter Y) (C g hg D)
      (gaussianCompactSurfaceDerivedAction Y g hg D Z F hk IX IC n hn z) x =
      compactTraceComparison Y g D Z (gaussianCompactSurfaceCurveComparison g hg D IB x) := by
  let y := gaussianCompactSurfaceCurveComparison g hg D IB x
  let u := gaussianCompactSurfaceDerivedAction Y g hg D Z F hk IX IC n hn z
  let C₀ := C g hg D
  let π := gaussianAnalyticParameter Y
  let : LocallyPathConnectedSpace ((Opens.toTopCat (W Y)).obj ((Opens.map π).obj (gaussianPrincipalAnalyticParameter g))) := hXL
  let : StronglyLocallyContractibleSpace ((Opens.toTopCat (W Y)).obj ((Opens.map π).obj (gaussianPrincipalAnalyticParameter g))) := hXS
  let : MetrizableSpace ((Opens.toTopCat (W Y)).obj ((Opens.map π).obj (gaussianPrincipalAnalyticParameter g))) := hXM
  have hx : (B g hg D IB).hom y = x := ConcreteCategory.congr_hom (B g hg D IB).inv_hom_id x
  have hBetti := @compact_action_eq_native_derived_of_open_eq _ _ _ Z F (A Y g) (Xop Y g) (eX Y g)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance _ _
    (f Y g) (q Y g hg D Z F hk) C₀.ν (hν Y g hg D Z F hk) C₀.i
    (gaussianCompactSurfaceProjection_left Y g hg D (F ≫ Z.first) (F ≫ Z.second) hk)
    inferInstance inferInstance inferInstance hXL hXS hXM IC IX inferInstance hR hF (hl Y g D Z F) n hn z hz y
  let b : Basic.singularCohomology Q (W Y) 5 := Z.forward y
  have h := compactSurfaceCoverAction_eq_of_Betti π C₀ IC IX IB (J Y) u y b hBetti
  have hcmp : (compactBettiSheafIso (J Y) 5).hom = (totalBettiSheafIso π (J Y) 5).hom :=
    compactBettiSheafIso_eq_totalBettiSheafIso (J Y) π 5
  rw [hx,← hcmp] at h
  exact h

#print axioms gaussianCompactSurfaceAction_eq_compactCorrespondence

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
