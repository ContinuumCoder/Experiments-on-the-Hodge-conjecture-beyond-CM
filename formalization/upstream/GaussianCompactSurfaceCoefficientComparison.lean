import MumfordUpstream.GaussianCompactSurfaceAction
import MumfordUpstream.CurveCompactRelativeSurface
import MumfordUpstream.GaussianCompactSurfaceSheetClass
import MumfordUpstream.CurveSurfaceBettiSheafComparison
import MumfordUpstream.CoveringFibreBetti

/-! The actual Leray coefficient has the cohomology class of the
relative algebraic surface on each selected sheet. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory TopologicalSpace Polynomial AlgebraicGeometry
open Mumford.Betti Mumford.Cubic Mumford.DeligneIntersectionComplex
open Mumford.CurveFiberStalk Mumford.FiberBettiStalk
open Mumford.CurveDerivedPushforward
open Mumford.FiniteDirectImage
open Mumford.GeometricCorrespondences (nativeProduct nativeProductFst nativeProductSnd)
open MumfordUpstream.CyclicPeriodCompactCurve MumfordUpstream.CurveSmoothRelativeProductModel
open MumfordUpstream.CurveFiniteSurfaceLeray MumfordUpstream.CurveSurfaceFibreSelectedSheet
open MumfordUpstream.CurveSurfaceDerivedFibreCoefficient MumfordUpstream.CurveSurfaceBettiSheafComparison
open MumfordUpstream.CoveringFibreBetti
open MumfordUpstream.ProjectiveSchemeCycleComparison MumfordUpstream.CurveCompactActionAnalyticOpen
open MumfordUpstream.RelativeSupportPullback MumfordUpstream.BettiPushforwardOpen
open MumfordUpstream.FiniteCoverProjectivePushforward MumfordUpstream.FiniteCoverCochainTrace
open MumfordUpstream.CurveFamilyDerivedAction MumfordUpstream.CurveSurfacePlacedFibreCoefficient
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Divisors.LineBundles.Graded.GlobalSpecialization.BundleCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Open.GradedOverRestriction.BundleCycles
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.Representatives
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

private abbrev P := compactPeriodParameterLine
private abbrev CS := Over Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev R₀ := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev ST {S : TopCat.{0}} (s : S) := TopCat.Sheaf.forget R₀ S ⋙ TopCat.Presheaf.stalkFunctor R₀ s
local instance gaussianSheetCoefficientDerived (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) :=
  HasDerivedCategory.standard _

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X]) (hg : g ≠ 0)
  {U V : CS} {r : U ⟶ V} {a : V ⟶ P} (D : CompletedHilbertMultisection r a g)
  {R : Variety} (G : R.toOver ⟶ (nativeProduct D.E Y.W).toOver)
  (hW : Y.W.complexDimension = 5) (hR : R.complexDimension = 5)
  (hG : IsProper G.left) (z : RationalDimensionCycle R 2)

private abbrev Z := relativeSurfaceCorrespondence D.dimension hW hR G hG z
private abbrev A := Y.parameter.left ⁻¹ᵁ (gaussianPrincipalParameterOpen g).opensRange
private abbrev Rp := relativeProductOpen D.parameter Y.parameter (A Y g)
private abbrev B := relativeProductOpenInclusion D.parameter Y.parameter (A Y g)
private abbrev Xop := gaussianPrincipalTotalOpen Y g
private abbrev X := TopCat.of (Xop Y g)
private abbrev f := gaussianPrincipalRestrictedMap Y g
private abbrev k := G ≫ nativeProductSnd D.E Y.W
private abbrev l := G ≫ nativeProductFst D.E Y.W
private abbrev C := D.cover hg
private abbrev W := (Opens.map (pointsMap (k Y g D G))).obj (Xop Y g)
private abbrev p₀ := inverseImageOpenMap (pointsMap (k Y g D G)) (Xop Y g)

variable (hBase : l Y g D G ≫ D.parameter = k Y g D G ≫ Y.parameter)
  (j : Rp Y g D ⟶ R.toOver) (hj : j ≫ G = B Y g D ≫ relativeInclusion D.parameter Y.parameter)
  (hPB : IsPullback (relativeProductOpenSecond D.parameter Y.parameter (A Y g)).left j.left
    (A Y g).ι (k Y g D G).left)

private abbrev Bop := openSchemeOver R.toOver ((k Y g D G).left ⁻¹ᵁ A Y g)
private abbrev pProper := inverseImageOpenMap_isProperMap_of_compact (pointsMap (k Y g D G)) (Xop Y g)
private abbrev q := gaussianCompactSurfaceProjection Y g hg D (l Y g D G) (k Y g D G) hBase
private abbrev ν := (C g hg D).ν
private abbrev h := gaussianCompactSurfaceProjection_over Y g hg D (l Y g D G) (k Y g D G) hBase
private abbrev hn := hR.symm.trans R.complexDimension_eq_transcendenceDimension

variable [IsOpenImmersion j.left] [IsNoetherian R.toOver.left] [MetrizableSpace R.analyticSpace]
  [IsIntegral (Rp Y g D).left] [Smooth (Rp Y g D).hom] [IsNoetherian (Rp Y g D).left]
  [MetrizableSpace (schemeComplexPoints (Rp Y g D))]
  [IsIntegral (Bop Y g D G).left] [Smooth (Bop Y g D G).hom] [IsNoetherian (Bop Y g D G).left]
  [MetrizableSpace (schemeComplexPoints (Bop Y g D G))]
  [hN : Nonempty ((k Y g D G).left ⁻¹ᵁ A Y g)] [hFin : IsFinite ((k Y g D G).left ∣_ A Y g)]
  [hEt : Etale ((k Y g D G).left ∣_ A Y g)] [PathConnectedSpace (W Y g D G)]
  [hXL : LocallyPathConnectedSpace (Xop Y g)] [hXS : StronglyLocallyContractibleSpace (Xop Y g)]
  [hXM : MetrizableSpace (Xop Y g)]
  [hCL : LocallyPathConnectedSpace (C g hg D).openCurve] [hCS : StronglyLocallyContractibleSpace (C g hg D).openCurve]
  [hCM : MetrizableSpace (C g hg D).openCurve]
  (IX : InjectiveResolution (constantRationalSheaf (X Y g)))
  (IC : InjectiveResolution (constantRationalSheaf (C g hg D).openCurve))

private abbrev hp := @projection_isLocalDiffeomorph _ _ _ (Z Y g D G hW hR hG z) G (A Y g) (Xop Y g)
  (gaussianPrincipalTotalOpen_eq_schemeAnalyticOpen Y g) hN hFin hEt
private abbrev γ : cochainCocycles (Basic.singularCochains Q (TopCat.of (W Y g D G))) 4 := by
  let B' := openSchemeOver R.toOver ((G ≫ (Z Y g D G hW hR hG z).second).left ⁻¹ᵁ A Y g)
  let : IsIntegral B'.left := inferInstanceAs (IsIntegral (Bop Y g D G).left)
  let : Smooth B'.hom := inferInstanceAs (Smooth (Bop Y g D G).hom)
  let : IsNoetherian B'.left := inferInstanceAs (IsNoetherian (Bop Y g D G).left)
  let : MetrizableSpace (schemeComplexPoints B') :=
    inferInstanceAs (MetrizableSpace (schemeComplexPoints (Bop Y g D G)))
  exact gaussianCompactSurfaceCocycle Y g D (Z Y g D G hW hR hG z) G 3 (hn hR) z
private abbrev Pcover := coverOfProperAnalytic (p₀ Y g D G) (pProper Y g D G) (hp Y g D G hW hR hG z)
private abbrev u :
    (directImageConstant (C g hg D).ν)⟦(-4 : ℤ)⟧ ⟶ directImageConstant (f Y g) := by
  let B' := openSchemeOver R.toOver ((G ≫ (Z Y g D G hW hR hG z).second).left ⁻¹ᵁ A Y g)
  let : Nonempty ((G ≫ (Z Y g D G hW hR hG z).second).left ⁻¹ᵁ A Y g) := hN
  let : IsFinite ((G ≫ (Z Y g D G hW hR hG z).second).left ∣_ A Y g) := hFin
  let : Etale ((G ≫ (Z Y g D G hW hR hG z).second).left ∣_ A Y g) := hEt
  let : PathConnectedSpace ((Opens.map (pointsMap (G ≫ (Z Y g D G hW hR hG z).second))).obj
      (Xop Y g)) := inferInstanceAs (PathConnectedSpace (W Y g D G))
  let : IsIntegral B'.left := inferInstanceAs (IsIntegral (Bop Y g D G).left)
  let : Smooth B'.hom := inferInstanceAs (Smooth (Bop Y g D G).hom)
  let : IsNoetherian B'.left := inferInstanceAs (IsNoetherian (Bop Y g D G).left)
  let : MetrizableSpace (schemeComplexPoints B') :=
    inferInstanceAs (MetrizableSpace (schemeComplexPoints (Bop Y g D G)))
  exact gaussianCompactSurfaceDerivedAction Y g hg D (Z Y g D G hW hR hG z) G hBase IX IC 3 (hn hR) z

variable (c : ℂ) (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈
  (gaussianPrincipalParameterOpen g).opensRange) (M : GaussianSmoothFibre Y c)
private abbrev t := gaussianAnalyticFibreParameter g c hc
private abbrev β : TopCat.of M.F.analyticSpace ≅ fiberSpace (f Y g) (t g c hc) :=
  TopCat.isoOfHomeo (gaussianSmoothFibreAnalyticComparison Y g c hc M)
private abbrev readout : directImageStalk (f Y g) 4 (t g c hc) ⟶ M.F.rationalCohomology 4 := by
  let : LocallyPathConnectedSpace (gaussianPrincipalTotalSpace Y g) := hXL
  let : StronglyLocallyContractibleSpace (gaussianPrincipalTotalSpace Y g) := hXS
  let : MetrizableSpace (gaussianPrincipalTotalSpace Y g) := hXM
  exact derivedStalkToFiberBetti (f Y g) IX 4 (t g c hc) ≫
    Functor.singularCohomologyPullback Q (β Y g c hc M).hom 4

variable (e : fiberSpace (ν g hg D) (t g c hc))
private abbrev j₀ := gaussianRelativeProductSheet Y g c hc M D.parameter e.val.val (congrArg Subtype.val e.property)
private abbrev CFin := (C g hg D).finiteFibres
private abbrev CClosed := finiteCover_isClosedMap (C g hg D).covering (CFin g hg D)

include hj hPB in
/-- The original selected coefficient on a covering sheet is the
cohomological restriction of the exact relative algebraic surface. -/
theorem exists_gaussianCompactSurfaceCoefficient_readout
    (w : SchemeDimensionCyclePoint (Rp Y g D).hom 3 →₀ ℚ)
    (hw : openOverGradedRestriction j 3 (projectiveToSchemeSurfaceCycle R 3 (hn hR) z) = w) :
    ∃ x : (ST (t g c hc)).obj (C g hg D).coefficient,
      readout Y g IX c hc M ((ST (t g c hc)).map
        (finiteCoverSurfaceCoefficient (ν g hg D) (CClosed g hg D) (CFin g hg D)
          (u Y g hg D G hW hR hG z hBase IX IC)) x) =
      Betti.Scheme.schemeBettiMap Q 4 (j₀ Y g hg D c hc M e)
        (GradedAbsoluteClass.BundleCycles.schemeGradedAbsoluteCycleClass (Rp Y g D) 3 2
          (GradedOpenClass.BundleCycles.openOverGraded_codimension j 3 2 (hn hR)) w) := by
  let t₀ := t g c hc
  let v := gaussianCompactSurfaceFibreSheet Y g hg D G j hj c hc M e
  let γ₀ := γ Y g D G hW hR hG z
  let P₀ := Pcover Y g D G hW hR hG z
  let q₀ := q Y g hg D G hBase
  let g₀ := ν g hg D
  let h₀ := h Y g hg D G hBase
  let : DiscreteTopology (fiberSpace g₀ t₀) := covering_fibre_discreteTopology g₀ t₀ (C g hg D).covering
  have hSrc := sourceToFibre_surjective_of_stalk_surjective g₀ IC t₀
    (stalkToFiberBetti_surjective_of_covering g₀ t₀ (C g hg D).covering 0)
  obtain ⟨x,hx⟩ := @exists_stalk_preimage_of_surfaceSheet_of_surjective
    _ (X Y g) _ _ _ P₀ (f Y g) q₀ g₀ h₀ t₀ inferInstance e v
    (gaussianCompactSurfaceFibreSheet_second Y g hg D G j hj c hc M e)
    (gaussianCompactSurfaceFibreSheet_first Y g hg D G hBase j hj c hc M e)
    (gaussianCompactSurfaceFibreSheet_unique Y g hg D G hBase j hj hPB c hc M e)
    inferInstance (CClosed g hg D) (CFin g hg D) hXL hXS hXM hCL hCS hCM IX IC γ₀ hSrc
  refine ⟨x,?_⟩
  rw [targetToFibre_eq_derivedStalkToFiberBetti] at hx
  let b := Functor.singularCohomologyPullback Q (β Y g c hc M).hom 4
  have he := congrArg b hx
  let B' := openSchemeOver R.toOver ((G ≫ (Z Y g D G hW hR hG z).second).left ⁻¹ᵁ A Y g)
  let : IsIntegral B'.left := inferInstanceAs (IsIntegral (Bop Y g D G).left)
  let : Smooth B'.hom := inferInstanceAs (Smooth (Bop Y g D G).hom)
  let : IsNoetherian B'.left := inferInstanceAs (IsNoetherian (Bop Y g D G).left)
  let : MetrizableSpace (schemeComplexPoints B') :=
    inferInstanceAs (MetrizableSpace (schemeComplexPoints (Bop Y g D G)))
  have hg₀ := surfaceRepresentative_class_eq (Z Y g D G hW hR hG z) G (A Y g) (Xop Y g)
    (gaussianPrincipalTotalOpen_eq_schemeAnalyticOpen Y g) 3 (hn hR) z
  change cochainClass _ 4 γ₀ = Functor.singularCohomologyPullback Q (W Y g D G).inclusion' 4
    (R.rationalCycleClass 2 z) at hg₀
  rw [hg₀] at he
  exact he.trans (gaussianCompactSurfaceSheet_class Y g hg D G j hj c hc M e 3 (hn hR) z w hw)

#print axioms exists_gaussianCompactSurfaceCoefficient_readout

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
