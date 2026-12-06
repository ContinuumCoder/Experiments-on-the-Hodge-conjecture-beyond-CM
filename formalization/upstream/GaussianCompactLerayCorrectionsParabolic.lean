import MumfordUpstream.GaussianCompactLerayCorrections
import MumfordUpstream.CurveCoverCompactImage

/-! The fibre edge correction and the compact surface correspondences
remove the restriction of an odd class to the marked Gaussian open. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory TopologicalSpace Polynomial
open Mumford.Cubic Mumford.Betti
open Mumford.Coniveau (geometricConiveau)
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport
open Mumford.CurveDerivedPushforward Mumford.RationalLerayEdgeNaturality
open Mumford.LerayFiberRestriction
open Mumford.CurveSheafLifting
open Mumford.FiniteDirectImage
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.CurveMarkedOpenLeray MumfordUpstream.CurveMarkedSurfaceCorrections
open MumfordUpstream.CurveFiniteSurfaceLeray MumfordUpstream.RationalBettiOpenRestriction
open MumfordUpstream.CurveCoverOpenNormalization MumfordUpstream.CurveCoverCompactImage
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open scoped BigOperators

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3800000

private abbrev Q := ModuleCat.of ℚ ℚ
local instance gaussianParabolicLerayCorrectionDerived (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance gaussianParabolicLerayCorrectionModuleDerived : HasDerivedCategory (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X])

private abbrev W := schemeComplexPointsFunctor.obj Y.W.toOver

private abbrev B := schemeComplexPointsFunctor.obj compactPeriodParameterLine
private abbrev V : Opens B := gaussianPrincipalAnalyticParameter g
private abbrev O := (Opens.toTopCat B).obj (V g)
private abbrev S := gaussianPrincipalTotalSpace Y g
private abbrev T := gaussianPrincipalTotalOpen Y g
private abbrev i := gaussianPrincipalMarkedInclusion Y g
private abbrev hi := (gaussianPrincipalMarkedOpen Y g).isOpenEmbedding
private abbrev f := gaussianAnalyticParameter Y
private abbrev f₀ := gaussianPrincipalRestrictedMap Y g
private abbrev d := gaussianPrincipalRestrictedSign Y g
private abbrev hd := gaussianPrincipalRestrictedSign_isOpenEmbedding Y g
private abbrev K := directImageConstant (f₀ Y g)
private abbrev a := sourceRestrictionImageQuotient (i Y g) (f₀ Y g)
  (𝟙 _ - sourceOverEndomorphism (f₀ Y g) (d Y g) (gaussianPrincipalRestrictedSign_over Y g))

variable [LocallyPathConnectedSpace (W Y)] [StronglyLocallyContractibleSpace (W Y)]
  [MetrizableSpace (W Y)] (J : InjectiveResolution (constantRationalSheaf (W Y)))

private abbrev α := (compactBettiSheafIso J 5).hom
private abbrev ρ := restrictCohomology (T Y g).inclusion' (T Y g).isOpenEmbedding 5
private abbrev C5 (X : TopCat.{0}) := rationalSheafCohomology X 5 (constantRationalSheaf X)
private abbrev Cover := GaussianSurfaceCover g
private abbrev CoverImage (C : Cover g) :=
  directImageConstant (@CompactSurfaceCover.ν B (V g) C)

/-- The first ordinary Leray coefficient of an actual compact class
belongs to parabolic cohomology after taking its odd quotient. -/
abbrev GaussianCompactParabolicReadout : Prop :=
  let t := DerivedCategory.Plus.TStructure.t (C := RationalSheaves (O g))
  ∀ (x : Y.W.rationalCohomology 5)
    (y : (rationalHypercohomology (O g) 5).obj ((t.truncLE 4).obj (K Y g))),
    lerayStepOne (f₀ Y g) 5 y = ρ Y g (α Y J x) →
    sheafCohomologyMap (a Y g) 1 ((firstStepToDegreeOne (O g) 4).app (K Y g) y) ∈
      @parabolicImage (O g) B (@Opens.inclusion' B (V g)) (gaussianOddCoefficient Y g)

private def bettiOddProjection : Module.End ℚ (Y.W.rationalCohomology 5) :=
  (2 : ℚ)⁻¹ • (LinearMap.id - pullback Y.sign 5)

private theorem bettiOddProjection_mem (moving : GeometricConiveauPullbackInDegreeFive)
    (hW : Y.W.complexDimension = 5)
    (x : Y.W.rationalCohomology 5) (hx : x ∈ geometricConiveau Y.W 2 5) :
    bettiOddProjection Y x ∈ geometricConiveau Y.W 2 5 :=
  Submodule.smul_mem _ _ (Submodule.sub_mem _ hx (moving Y.sign hW hW hx))

private theorem restrict_oddProjection
    (hSign : ∀ x : Y.W.rationalCohomology 5,
      restrictCohomology (d Y g) (hd Y g) 5 (ρ Y g (α Y J x)) =
        ρ Y g (α Y J (pullback Y.sign 5 x)))
    (x : Y.W.rationalCohomology 5) :
    ρ Y g (α Y J (bettiOddProjection Y x)) =
      oddCohomologyProjection (d Y g) (hd Y g) (ρ Y g (α Y J x)) := by
  change (ρ Y g).hom ((α Y J).hom ((2 : ℚ)⁻¹ • (x - pullback Y.sign 5 x))) =
    (2 : ℚ)⁻¹ • (ρ Y g (α Y J x) - restrictCohomology (d Y g) (hd Y g) 5 (ρ Y g (α Y J x)))
  rw [map_smul,map_sub,map_smul,map_sub,hSign]

/-- Construct the correction whose compact singular restriction is
zero on the marked open. The data match the degree-five Leray edge, the
geometric sign, and the actions of the actual compact cycle classes. -/
theorem exists_gaussianCompactLerayCorrections_of_parabolicReadout
    (parabolicity : GaussianCompactParabolicReadout Y g J)
    (moving : GeometricConiveauPullbackInDegreeFive)
    (hW : Y.W.complexDimension = 5)
    (s : schemeComplexPoints compactPeriodParameterLine)
    (F : Variety) (hF : F.complexDimension = 4) (e : F.toOver ≅ actualComplexFibre Y.parameter s)
    (hchart : ContractibleProductChartBasis (f₀ Y g))
    (hs : schemeComplexPoints.underlying s ∈ (gaussianPrincipalParameterOpen g).opensRange)
    (hN : geometricConiveau Y.W 1 3 = ⊤)
    (hAff : IsIso ((firstStepToDegreeOne (TopCat.of (V g)) 4).app (directImageConstant (i Y g ≫ f₀ Y g))))
    (hEdge : ∀ x : Y.W.rationalCohomology 5,
      pullback (e.hom ≫ complexFibreProjection Y.parameter s) 5 x = 0 →
      lerayEdge (f₀ Y g) 5 (ρ Y g (α Y J x)) = 0)
    (hSign : ∀ x : Y.W.rationalCohomology 5,
      restrictCohomology (d Y g) (hd Y g) 5 (ρ Y g (α Y J x)) =
        ρ Y g (α Y J (pullback Y.sign 5 x)))
    {I : Type} [Fintype I] (C : I → Cover g)
    (u : ∀ i, (CoverImage g (C i))⟦(-4 : ℤ)⟧ ⟶ K Y g)
    (A : I → Variety) (Z : ∀ i, CurveCorrespondence (A i) Y.W)
    (hProper : ∀ i, IsProper (Z i).second.left)
    (β : ∀ i, (C i).cohomology →ₗ[ℚ] (A i).rationalCohomology 1)
    (hAction : ∀ (i : I) (z : (C i).cohomology),
      surfaceCoverAction Y g (C i) (u i) z = surfaceCorrespondenceAction Y g J (A i) (Z i) (β i z))
    (split : hasCoefficientSplit Y g C u) :
    ∀ b : Y.odd, ∃ y ∈ geometricConiveau Y.W 2 5,
      Functor.singularCohomologyPullback Q (i Y g ≫ (T Y g).inclusion') 5 (b.val - y) = 0 := by
  classical
  intro b
  have hb : pullback Y.sign 5 b.val = -b.val := by
    have h : pullback Y.sign 5 b.val + b.val = 0 := b.property
    exact eq_neg_of_add_eq_zero_left h
  obtain ⟨y,hyN,hyOdd,hyF⟩ := exists_gaussianFibreEdgeCorrection_of_nativePrimitive
    Y g hW hchart s hs F hF e hN b.val hb
  let x := b.val - y
  have hxF : pullback (e.hom ≫ complexFibreProjection Y.parameter s) 5 x = 0 := by
    rw [show x = b.val - y from rfl, map_sub,hyF,sub_self]
  have hxOdd : pullback Y.sign 5 x = -x := by
    rw [show x = b.val - y from rfl,map_sub,hb,hyOdd]
    abel
  have hOdd : restrictCohomology (d Y g) (hd Y g) 5 (ρ Y g (α Y J x)) =
      -(ρ Y g (α Y J x)) := by
    rw [hSign,hxOdd]
    exact ((ρ Y g).hom.comp (α Y J).hom).map_neg x
  have hLower : ρ Y g (α Y J x) ∈ LinearMap.range (lerayStepOne (f₀ Y g) 5).hom := by
    rw [lerayStepOne_range_eq_ker_edge]
    exact LinearMap.mem_ker.mpr (hEdge x hxF)
  obtain ⟨w,hw⟩ := hLower
  obtain ⟨v,hv⟩ := exists_surfaceCorrections_zero_on_markedOpen_of_parabolic (f Y)
    (i Y g) (hi Y g) (d Y g) (hd Y g) (gaussianPrincipalRestrictedSign_over Y g)
    C u hAff (α Y J x) w hw hOdd (parabolicity x w hw) split
  let c (i : I) := bettiOddProjection Y ((Z i).forward (β i (v i)))
  have hc (i : I) : c i ∈ geometricConiveau Y.W 2 5 :=
    bettiOddProjection_mem Y moving hW _ ((Z i).forward_mem_coniveau_two (hProper i) _)
  refine ⟨y + ∑ i, c i, Submodule.add_mem _ hyN (Submodule.sum_mem _ (fun i _ => hc i)), ?_⟩
  apply singularRestriction_zero_of_nestedSheafRestriction_zero J (T Y g) (gaussianPrincipalMarkedOpen Y g) 5
  have hsum :
      ρ Y g (α Y J (∑ i, c i)) =
        ∑ i, oddCohomologyProjection (d Y g) (hd Y g) (compactSurfaceCoverAction (f Y) (C i) (u i) (v i)) := by
    change (ρ Y g).hom ((α Y J).hom (∑ i, c i)) = _
    rw [map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change _ = oddCohomologyProjection (d Y g) (hd Y g) (surfaceCoverAction Y g (C i) (u i) (v i))
    rw [hAction]
    exact restrict_oddProjection Y g J hSign _
  have hdiff : b.val - (y + ∑ i, c i) = x - ∑ i, c i := by
    exact sub_add_eq_sub_sub _ _ _
  rw [hdiff]
  change restrictCohomology (i Y g) (hi Y g) 5 ((ρ Y g).hom ((α Y J).hom (x - ∑ i, c i))) = 0
  rw [map_sub,map_sub]
  change restrictCohomology (i Y g) (hi Y g) 5 (ρ Y g (α Y J x) - ρ Y g (α Y J (∑ i, c i))) = 0
  rw [hsum]
  exact hv

#print axioms exists_gaussianCompactLerayCorrections_of_parabolicReadout

/-- The native Betti comparisons identify the Leray edge and the
involution used in the compact correction. -/
theorem exists_gaussianCompactCorrections_of_surfaceActions_and_parabolicReadout
    [LocallyPathConnectedSpace (S Y g)] [StronglyLocallyContractibleSpace (S Y g)] [MetrizableSpace (S Y g)]
    (J₀ : InjectiveResolution (constantRationalSheaf (S Y g)))
    (parabolicity : GaussianCompactParabolicReadout Y g J)
    (moving : GeometricConiveauPullbackInDegreeFive)
    (hW : Y.W.complexDimension = 5)
    (hg : g ≠ 0) (hchart : ContractibleProductChartBasis (f₀ Y g))
    (s : schemeComplexPoints compactPeriodParameterLine)
    (hs : schemeComplexPoints.underlying s ∈ (gaussianPrincipalParameterOpen g).opensRange)
    (F : Variety) (hF : F.complexDimension = 4) (e : F.toOver ≅ actualComplexFibre Y.parameter s)
    (hN : geometricConiveau Y.W 1 3 = ⊤)
    (hAff : IsIso ((firstStepToDegreeOne (TopCat.of (V g)) 4).app (directImageConstant (i Y g ≫ f₀ Y g))))
    {I : Type} [Fintype I] (C : I → Cover g)
    (u : ∀ i, (CoverImage g (C i))⟦(-4 : ℤ)⟧ ⟶ K Y g)
    (A : I → Variety) (Z : ∀ i, CurveCorrespondence (A i) Y.W)
    (hProper : ∀ i, IsProper (Z i).second.left)
    (β : ∀ i, (C i).cohomology →ₗ[ℚ] (A i).rationalCohomology 1)
    (hAction : ∀ (i : I) (z : (C i).cohomology),
      surfaceCoverAction Y g (C i) (u i) z = surfaceCorrespondenceAction Y g J (A i) (Z i) (β i z))
    (split : hasCoefficientSplit Y g C u) :
    ∀ b : Y.odd, ∃ y ∈ geometricConiveau Y.W 2 5,
      Functor.singularCohomologyPullback Q (i Y g ≫ (T Y g).inclusion') 5 (b.val - y) = 0 :=
  exists_gaussianCompactLerayCorrections_of_parabolicReadout Y g J parabolicity moving hW s F hF e hchart hs
    hN hAff (gaussianPrincipal_lerayEdge_zero_of_fibre_zero Y g J J₀ hg hchart s hs F e)
    (gaussianPrincipal_restrictSignBetti Y g J J₀) C u A Z hProper β hAction split

#print axioms exists_gaussianCompactCorrections_of_surfaceActions_and_parabolicReadout

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
