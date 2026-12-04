import MumfordUpstream.CurveCompactActionDerivedBetti
import MumfordUpstream.SchemeOpenEtaleLocalDiffeomorph

/-! Compute the compact cycle action on an analytically presented open
that agrees with the algebraic restriction. -/

namespace MumfordUpstream.CurveCompactActionAnalyticOpen

open CategoryTheory TopologicalSpace AlgebraicGeometry
open Mumford.Betti Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open MumfordUpstream.CurveCompactActionDerivedBetti MumfordUpstream.CurveSurfaceDerivedBettiClasses
open MumfordUpstream.CurveSurfaceCycleSchemeOpen
open MumfordUpstream.CurveFamilyDerivedAction MumfordUpstream.RelativeSupportPullback MumfordUpstream.BettiPushforwardOpen
open MumfordUpstream.FiniteCoverProjectivePushforward MumfordUpstream.FiniteCoverCochainTrace
open MumfordUpstream.SchemeOpenEtaleLocalDiffeomorph
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Cycles.Functoriality
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.Representatives
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2900000

private abbrev R := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev K := Basic.singularCochains Q
private abbrev pull := @Functor.singularCohomologyPullback ℚ _ Q
private abbrev top (T : Variety) := TopCat.of T.analyticSpace
local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance : HasDerivedCategory R := HasDerivedCategory.standard _

variable {C X B : Variety} (Z : CurveCorrespondence C X) (F : B.toOver ⟶ Z.product.toOver)
  (A : X.toOver.left.Opens) (V : Opens X.analyticSpace)

private abbrev G := F ≫ Z.second
private abbrev W := (Opens.map (pointsMap (G Z F))).obj V
private abbrev p := inverseImageOpenMap (pointsMap (G Z F)) V
private abbrev hp := inverseImageOpenMap_isProperMap_of_compact (pointsMap (G Z F)) V
private abbrev Bop := openSchemeOver B.toOver ((G Z F).left ⁻¹ᵁ A)
private abbrev hdB (d : ℕ) := d+2 = Foundations.Scheme.TranscendenceDimension.schemeTranscendenceDimension B.toOver.hom

variable (hV : V = schemeAnalyticOpen X.toOver A)

include hV in
theorem projection_isLocalDiffeomorph [Nonempty ((G Z F).left ⁻¹ᵁ A)]
    [IsFinite ((G Z F).left ∣_ A)] [Etale ((G Z F).left ∣_ A)] :
    IsLocalDiffeomorph 𝓘(ℂ, Fin B.complexDimension → ℂ) 𝓘(ℂ, Fin X.complexDimension → ℂ) ω (p Z F V) := by
  subst V
  exact inverseImageOpenMap_isLocalDiffeomorph_of_finite_etale (G Z F) A

variable [IsNoetherian B.toOver.left] [MetrizableSpace B.analyticSpace]
  [IsIntegral (Bop Z F A).left] [Smooth (Bop Z F A).hom] [IsNoetherian (Bop Z F A).left]
  [MetrizableSpace (ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints (Bop Z F A))]

def surfaceRepresentative (n : ℕ) (hn : hdB (B := B) n) (z : RationalDimensionCycle B 2) :
    cochainCocycles (K (TopCat.of (W Z F V))) 4 := by
  subst V
  exact compactSurfaceRepresentative Z F A n hn z

/-- The actual cochain class is the restriction of the compact surface
class on the preserved open. -/
theorem surfaceRepresentative_class_eq (n : ℕ) (hn : hdB (B := B) n) (z : RationalDimensionCycle B 2) :
    cochainClass _ 4 (surfaceRepresentative Z F A V hV n hn z) =
      pull (W Z F V).inclusion' 4 (B.rationalCycleClass 2 z) := by
  subst V
  change cochainClass _ 4 (compactSurfaceRepresentative Z F A n hn z) = _
  exact (Classical.choose_spec (cochainClass_surjective _ 4 (restrictedSchemeSurfaceClass (G Z F) A n hn z))).trans
    (restrictedSchemeSurfaceClass_eq (G Z F) A n hn z)

variable {T S : TopCat.{0}} (f : TopCat.of V ⟶ S) (q : TopCat.of (W Z F V) ⟶ T) (g : T ⟶ S)
  (h : q ≫ g = p Z F V ≫ f) (j : T ⟶ top C)
  (hj : q ≫ j = (W Z F V).inclusion' ≫ pointsMap (F ≫ Z.first))
  [LocallyPathConnectedSpace T] [StronglyLocallyContractibleSpace T] [MetrizableSpace T]
  [LocallyPathConnectedSpace V] [StronglyLocallyContractibleSpace V] [MetrizableSpace V]
  (IC : InjectiveResolution (constantRationalSheaf T)) (IX : InjectiveResolution (constantRationalSheaf (TopCat.of V)))

variable [PathConnectedSpace (W Z F V)]

/-- The shifted derived operation on the analytically presented open. -/
def surfaceActionOnAnalyticOpen
    (hl : IsLocalDiffeomorph 𝓘(ℂ, Fin B.complexDimension → ℂ) 𝓘(ℂ, Fin X.complexDimension → ℂ) ω (p Z F V))
    (n : ℕ) (hn : hdB (B := B) n) (z : RationalDimensionCycle B 2) :
    (directImageConstant g)⟦(-4 : ℤ)⟧ ⟶ directImageConstant f :=
  let γ := surfaceRepresentative Z F A V hV n hn z
  let P := coverOfProperAnalytic (p Z F V) (hp Z F V) hl
  actionDerived P f q g h γ.val ((mem_cochainCocycles_iff _ _ _).mp γ.property) IC IX

private def compactClassOnAnalyticOpen (a : C.rationalCohomology 1) :
    Basic.singularCohomology Q (TopCat.of V) 5 :=
  let jX : TopCat.of V ⟶ top X := TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
  let b : Basic.singularCohomology Q (top X) 5 := Z.forward a
  pull jX 5 b

include hj in
/-- The native shifted action equals restriction of the original compact
correspondence, with no choice of a presentation for the analytic open. -/
theorem compact_action_eq_native_derived_of_open_eq
    (hB : B.complexDimension = 5) (hF : IsProper F.left)
    (hl : IsLocalDiffeomorph 𝓘(ℂ, Fin B.complexDimension → ℂ) 𝓘(ℂ, Fin X.complexDimension → ℂ) ω (p Z F V))
    (n : ℕ) (hn : hdB (B := B) n) (z : RationalDimensionCycle B 2)
    (hz : Z.cycle = UnitCap.cyclePushforward F hF 2 3 (by simp [Z.productDimension,hB]) z)
    (a : C.rationalCohomology 1) :
    let opC := (Opens.map g).obj (⊤ : Opens S)
    let opX := (Opens.map f).obj (⊤ : Opens S)
    ((surfaceSourceBettiIso g IC).hom ≫ (rationalHypercohomology S 5).map
      (surfaceActionOnAnalyticOpen Z F A V hV f q g h IC IX hl n hn z) ≫
      (surfaceTargetBettiIso f IX).hom)
      (pull opC.inclusion' 1 (pull j 1 a)) =
      pull opX.inclusion' 5 (compactClassOnAnalyticOpen Z V a) := by
  subst V
  unfold surfaceActionOnAnalyticOpen surfaceRepresentative
  exact compact_action_eq_native_derived Z F A f q g h j hj IC IX hB hF hl n hn z hz a

#print axioms compact_action_eq_native_derived_of_open_eq

end
end MumfordUpstream.CurveCompactActionAnalyticOpen
