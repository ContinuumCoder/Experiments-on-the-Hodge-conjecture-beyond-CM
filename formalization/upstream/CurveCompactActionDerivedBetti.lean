import MumfordUpstream.CurveSurfaceDerivedBettiClasses
import MumfordUpstream.CurveSurfaceActionOpenClasses
import MumfordUpstream.CurveSurfaceCycleSchemeOpen

/-! # The compact correspondence realizes the native surface action -/

namespace MumfordUpstream.CurveCompactActionDerivedBetti

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry
open Mumford.Betti Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open MumfordUpstream.CurveSurfaceDerivedBettiClasses MumfordUpstream.CurveSurfaceActionOpenClasses
open MumfordUpstream.CurveFamilyDerivedAction MumfordUpstream.CurveSurfaceCycleSchemeOpen
open MumfordUpstream.RelativeSupportPullback MumfordUpstream.BettiPushforwardOpen
open MumfordUpstream.FiniteCoverProjectivePushforward MumfordUpstream.FiniteCoverCochainTrace
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Cycles.Functoriality
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.Representatives
open OAI.AlgebraicTopology.Products.CupCohomology OAI.AlgebraicTopology.Products.CupCohomologyAlgebra
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

private abbrev R := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev K := Basic.singularCochains Q
private abbrev pull := @Functor.singularCohomologyPullback ℚ _ Q
private abbrev top (T : Variety) := TopCat.of T.analyticSpace

local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) := HasDerivedCategory.standard _
local instance : HasDerivedCategory R := HasDerivedCategory.standard _
local instance (S : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology S) R := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget R) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

variable {C X B : Variety} (Z : CurveCorrespondence C X) (F : B.toOver ⟶ Z.product.toOver)
  (A : X.toOver.left.Opens)

private abbrev G := F ≫ Z.second
private abbrev V := schemeAnalyticOpen X.toOver A
private abbrev W := (Opens.map (pointsMap (G Z F))).obj (V A)
private abbrev p := inverseImageOpenMap (pointsMap (G Z F)) (V A)
private abbrev hp := inverseImageOpenMap_isProperMap_of_compact (pointsMap (G Z F)) (V A)
private abbrev Bop := openSchemeOver B.toOver ((G Z F).left ⁻¹ᵁ A)
private abbrev hdB (d : ℕ) := d+2 = Foundations.Scheme.TranscendenceDimension.schemeTranscendenceDimension B.toOver.hom

private def compactCurveOpenClass (a : C.rationalCohomology 1) :
    Basic.singularCohomology Q (TopCat.of (V A)) 5 :=
  let jX : TopCat.of (V A) ⟶ top X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let v : Basic.singularCohomology Q (top X) 5 := Z.forward a
  pull jX 5 v

variable [IsNoetherian B.toOver.left] [MetrizableSpace B.analyticSpace]
  [IsIntegral (Bop Z F A).left] [Smooth (Bop Z F A).hom] [IsNoetherian (Bop Z F A).left]
  [MetrizableSpace (ComplexPoints.Analytic.SchemePointHomeomorphs.schemeComplexPoints (Bop Z F A))]

private abbrev γClass (d : ℕ) (hd : hdB (B := B) d) (z : RationalDimensionCycle B 2) :=
  restrictedSchemeSurfaceClass (G Z F) A d hd z

/-- Choose an actual Betti representative of the native scheme cycle on
the finite-cover open of the family. -/
def compactSurfaceRepresentative (d : ℕ) (hd : hdB (B := B) d) (z : RationalDimensionCycle B 2) :
    cochainCocycles (K (TopCat.of (W Z F A))) 4 :=
  Classical.choose (cochainClass_surjective _ 4 (γClass Z F A d hd z))

private theorem compactSurfaceRepresentative_class (d : ℕ) (hd : hdB (B := B) d)
    (z : RationalDimensionCycle B 2) :
    cochainClass _ 4 (compactSurfaceRepresentative Z F A d hd z) = γClass Z F A d hd z :=
  Classical.choose_spec (cochainClass_surjective _ 4 (γClass Z F A d hd z))

private theorem commute_surface_curve (Y : TopCat.{0}) (c : Basic.singularCohomology Q Y 4)
    (a : Basic.singularCohomology Q Y 1) : singularCohomologyCup Y 4 1 c a = singularCohomologyCup Y 1 4 a c := by
  have h := OAI.AlgebraicTopology.Products.CupGradedCommutativity.singularCohomologyCup_graded_comm Y c a
  have hs : (-1 : ℚ) ^ (4 * 1 : ℕ) = 1 := by decide
  rw [hs, one_smul] at h
  exact h

variable {T S : TopCat.{0}} (f : TopCat.of (V A) ⟶ S) (q : TopCat.of (W Z F A) ⟶ T) (g : T ⟶ S)
  (h : q ≫ g = p Z F A ≫ f) (j : T ⟶ top C)
  (hj : q ≫ j = (W Z F A).inclusion' ≫ pointsMap (F ≫ Z.first))
  [LocallyPathConnectedSpace T] [StronglyLocallyContractibleSpace T] [MetrizableSpace T]
  [LocallyPathConnectedSpace (V A)] [StronglyLocallyContractibleSpace (V A)] [MetrizableSpace (V A)]
  (IC : InjectiveResolution (constantRationalSheaf T)) (IX : InjectiveResolution (constantRationalSheaf (TopCat.of (V A))))

include hj in
/-- Apply the native shifted family operation to the restriction of a
compact curve class. It agrees with restriction of the original compact
algebraic correspondence, through the exact degree-five Betti comparison. -/
theorem compact_action_eq_native_derived [PathConnectedSpace (W Z F A)]
    (hB : B.complexDimension = 5) (hF : IsProper F.left)
    (hl : IsLocalDiffeomorph 𝓘(ℂ, Fin B.complexDimension → ℂ) 𝓘(ℂ, Fin X.complexDimension → ℂ) ω (p Z F A))
    (d : ℕ) (hd : hdB (B := B) d) (z : RationalDimensionCycle B 2)
    (hz : Z.cycle = UnitCap.cyclePushforward F hF 2 3 (by simp [Z.productDimension, hB]) z)
    (a : C.rationalCohomology 1) :
    let γ := compactSurfaceRepresentative Z F A d hd z
    let P := coverOfProperAnalytic (p Z F A) (hp Z F A) hl
    let opC := (Opens.map g).obj (⊤ : Opens S)
    let opX := (Opens.map f).obj (⊤ : Opens S)
    ((surfaceSourceBettiIso g IC).hom ≫ (rationalHypercohomology S 5).map
      (actionDerived P f q g h γ.val ((mem_cochainCocycles_iff _ _ _).mp γ.property) IC IX) ≫
      (surfaceTargetBettiIso f IX).hom)
      (pull opC.inclusion' 1 (pull j 1 a)) =
      pull opX.inclusion' 5 (compactCurveOpenClass Z A a) := by
  let γ := compactSurfaceRepresentative Z F A d hd z
  let P := coverOfProperAnalytic (p Z F A) (hp Z F A) hl
  let opC := (Opens.map g).obj (⊤ : Opens S)
  let opX := (Opens.map f).obj (⊤ : Opens S)
  let a₀ := pull j 1 a
  obtain ⟨α, hα⟩ := cochainClass_surjective (K (TopCat.of opC)) 1 (pull opC.inclusion' 1 a₀)
  let η := (mem_cochainCocycles_iff (K (TopCat.of (W Z F A))) 4 γ.val).mp γ.property
  let M := (surfaceSourceBettiIso g IC).hom ≫ (rationalHypercohomology S 5).map
    (actionDerived P f q g h γ.val η IC IX) ≫ (surfaceTargetBettiIso f IX).hom
  have hc := nativeSurfaceAction_on_cocycle P f q g h IX IC γ α
  have h₀ : M (pull opC.inclusion' 1 a₀) = _ := (congrArg M hα).symm.trans hc
  have h₁ := surfaceActionCocycle_class_restrict P f q g h ⊤ γ 1 a₀ α hα
  rw [show cochainClass _ _ γ = γClass Z F A d hd z from compactSurfaceRepresentative_class Z F A d hd z,
    commute_surface_curve] at h₁
  have hCurve : pull q 1 a₀ = pull ((W Z F A).inclusion' ≫ pointsMap (F ≫ Z.first)) 1 a := by
    have hc := ConcreteCategory.congr_hom (Functor.singularCohomologyPullback_comp Q q j 1).symm a
    change (pull q 1) (pull j 1 a) = pull (q ≫ j) 1 a at hc
    exact hc.trans (congrArg (fun v => pull v 1 a) hj)
  rw [hCurve] at h₁
  exact h₀.trans (h₁.trans (congrArg (pull opX.inclusion' 5)
    (compact_action_eq_scheme_surface_trace Z F A hB hF hl d hd z hz a).symm))

#print axioms compact_action_eq_native_derived

end

end MumfordUpstream.CurveCompactActionDerivedBetti
