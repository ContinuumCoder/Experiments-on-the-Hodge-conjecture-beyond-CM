import MumfordUpstream.GaussianTestFibrePullback
import MumfordUpstream.GaussianOddSurfaceBasis
import MumfordUpstream.GaussianClassicalLocalSystems
import MumfordUpstream.ProjectiveSurfaceFamilyMonodromy
import MumfordUpstream.GaussianRestrictedSchemePoints
import MumfordUpstream.CurveTestFamilyCompactEdge
import MumfordUpstream.GaussianCompactLerayCorrectionsParabolic

/-! Compact projective tests give the parabolic first Leray coefficient
of a restricted compact Gaussian class. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory TopologicalSpace TopCat.Presheaf Polynomial
open Mumford.Betti Mumford.Cubic Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open Mumford.LerayFiberRestriction Mumford.RationalLerayEdgeNaturality Mumford.SimplyConnectedLocalSheaf
open Mumford.CurveConstantExtension Mumford.CurveSheafLifting
open MumfordUpstream.CurveProjectiveHilbertFamilies MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.CurveCoverCompactImage MumfordUpstream.CompactPunctureGerms
open MumfordUpstream.FamilyBettiPullback MumfordUpstream.PrincipalCurveFibre
open MumfordUpstream.RationalBettiOpenRestriction
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Divisors.LineBundles.Graded.GlobalSpecialization.BundleCycles
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme
open OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

private abbrev B := compactPeriodParameterLine
private abbrev top := schemeComplexPointsFunctor.obj
private abbrev map {X Y : Over ProjectiveSpace.complexBase} (u : X ⟶ Y) := schemeComplexPointsFunctor.map u
private abbrev Op {X : TopCat.{0}} (V : Opens X) := (Opens.toTopCat X).obj V
private abbrev S (g : ℂ[X]) := (gaussianPrincipalParameterOpen g).opensRange
private abbrev V (g : ℂ[X]) : Opens (top B) := gaussianPrincipalAnalyticParameter g
private abbrev ST {X : TopCat.{0}} (s : X) := rationalStalkFunctor s

local instance gaussianParabolicCompactDerived (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) :=
  HasDerivedCategory.standard _
local instance gaussianParabolicCompactModuleDerived : HasDerivedCategory (ModuleCat.{0} ℚ) :=
  HasDerivedCategory.standard _
local instance gaussianCompactTestVarietyPaths (W : Variety) : LocallyPathConnectedSpace (top W.toOver) :=
  ChartLocalContractible.locallyPathConnectedSpace_of_chartedSpace W.analyticModel W.analyticSpace
local instance gaussianCompactTestVarietyContractible (W : Variety) : StronglyLocallyContractibleSpace (top W.toOver) :=
  ChartLocalContractible.stronglyLocallyContractibleSpace_of_chartedSpace W.analyticModel W.analyticSpace
local instance gaussianCompactTestVarietyMetrizable (W : Variety) : MetrizableSpace (top W.toOver) :=
  inferInstanceAs (MetrizableSpace W.analyticSpace)
local instance gaussianCompactTestOpenPaths (W : Variety) (U : Opens (top W.toOver)) :
    LocallyPathConnectedSpace (Op U) := U.isOpen.locallyPathConnectedSpace
local instance gaussianCompactTestOpenContractible (W : Variety) (U : Opens (top W.toOver)) :
    StronglyLocallyContractibleSpace (Op U) := U.isOpen.stronglyLocallyContractibleSpace
local instance gaussianCompactTestOpenMetrizable (W : Variety) (U : Opens (top W.toOver)) :
    MetrizableSpace (Op U) := U.isOpenEmbedding.isEmbedding.metrizableSpace

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) (g : ℂ[X])

private abbrev W := top Y.W.toOver
private abbrev f := gaussianAnalyticParameter Y
private abbrev f₀ := gaussianPrincipalRestrictedMap Y g
private abbrev h₄ (X : TopCat.{0}) := DerivedCategory.Plus.homologyFunctor (RationalSheaves X) 4
private abbrev C := gaussianPrincipalTotalSpace Y g
private abbrev J₀ := injectiveResolution (constantRationalSheaf (C Y g))
private abbrev q := gaussianCompactFourToOdd Y g
private abbrev parameter (c : ℂ)
    (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ S g) : Op (V g) :=
  gaussianAnalyticFibreParameter g c hc

variable {I : Type} [Fintype I] (R : I → Variety) (a : ∀ i, (R i).toOver ⟶ Y.W.toOver)
private abbrev F (i : I) := a i ≫ Y.parameter
private abbrev testMap (i : I) : top (R i).toOver ⟶ top B := map (F Y R a i)
private abbrev testOpen (i : I) := (Opens.map (testMap Y R a i)).obj (V g)
private abbrev E (i : I) := injectiveResolution (constantRationalSheaf (top (R i).toOver))
private abbrev E₀ (i : I) := injectiveResolution (constantRationalSheaf (Op (testOpen Y g R a i)))
private abbrev testCommutes (i : I) : map (a i) ≫ f Y = testMap Y R a i :=
  (schemeComplexPointsFunctor.map_comp _ _).symm
private abbrev N (i : I) : RationalSheaves (Op (V g)) := (h₄ (Op (V g))).obj (directImageConstant
  (MumfordUpstream.RationalDirectImageOpenBaseChange.restrictedMap (testMap Y R a i) (V g)))

abbrev gaussianCompactTestMap (i : I) :=
  projectiveTestFamilyFourthPullback Y.parameter (a i) (V g) (J₀ Y g) (E₀ Y g R a i)

omit [Fintype I] in
theorem gaussianCompactTestMap_pairing_zero
    (c : ℂ) (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ S g)
    (F₀ : GaussianSmoothFibre Y c)
    (hDim : ∀ i, (R i).complexDimension = 3) (hDom : ∀ i, IsDominant (F Y R a i).left)
    (hS : ∀ i, Smooth ((F Y R a i).left ∣_ S g))
    (x : (ST (gaussianAnalyticFibreParameter g c hc)).obj (flatFamilyR4 (f₀ Y g)))
    (hx : ∀ i, (ST (gaussianAnalyticFibreParameter g c hc)).map
      (gaussianCompactTestMap Y g R a i) x = 0)
    (z : SchemeDimensionCyclePoint F₀.F.toOver.hom 2 →₀ ℚ)
    (hz : ∀ v ∈ z.support, ∃ i,
      (F₀.iso.hom ≫ CategoryTheory.Limits.pullback.fst Y.parameter.left (finiteParameterPoint c).left)
        v.val ∈ Set.range (a i).left) :
    pairing F₀.F 4 4 (by rw [F₀.dimension])
      (GradedAbsoluteClass.BundleCycles.schemeGradedAbsoluteCycleClass F₀.F.toOver 2 2
        (F₀.dimension.symm.trans F₀.F.complexDimension_eq_transcendenceDimension) z)
      (gaussianTestFibreReadout Y g c hc F₀ (J₀ Y g) x) = 0 :=
  gaussianTestStalks_pairing_cycle_eq_zero Y g c hc F₀ (J₀ Y g) a (E₀ Y g R a) hDim hDom hS x hx z hz

/-- A finite family of compact projective tests suffices as soon as
their actual fourth direct-image maps detect the kernel of the odd
quotient at the comparison point. -/
theorem gaussianCompactParabolicReadout_of_tests
    (J : InjectiveResolution (constantRationalSheaf (W Y)))
    (c : ℂ) (hc : schemeComplexPoints.underlying (finiteParameterPoint c) ∈ S g)
    (hC : ContractibleProductChartBasis (f₀ Y g))
    (hM : ContractibleProductChartBasis (gaussianPrincipalMarkedInclusion Y g ≫ f₀ Y g))
    (frame : StalkMonodromyFullFaithful (Op (V g)) (parameter g c hc))
    (finite : FiniteCoverMonodromy (parameter g c hc) frame)
    (hDim : ∀ i, (R i).complexDimension = 3) (hDom : ∀ i, IsDominant (F Y R a i).left)
    (hS : ∀ i, Smooth ((F Y R a i).left ∣_ S g))
    (hBasis : ∀ i, HasConnectedPreimageBasis
      ((Opens.map (testMap Y R a i)).obj (schemeAnalyticOpen B (S g))).inclusion')
    (hKer : (∀ i, HasLocalGermBasis (N Y g R a i)) →
      let s := parameter g c hc
      ∀ x : (ST s).obj (flatFamilyR4 (f₀ Y g)),
        (∀ i, (ST s).map (gaussianCompactTestMap Y g R a i) x = 0) → (ST s).map (q Y g) x = 0) :
    GaussianCompactParabolicReadout Y g J := by
  classical
  let s := parameter g c hc
  let _ : LocallyPathConnectedSpace (Op (V g)) := gaussianPrincipalParameter_locallyPathConnected g
  let _ : ∀ i, LocallyPathConnectedSpace (top (R i).toOver) := fun i => gaussianCompactTestVarietyPaths (R i)
  let _ : ∀ i, StronglyLocallyContractibleSpace (top (R i).toOver) := fun i => gaussianCompactTestVarietyContractible (R i)
  let _ : ∀ i, MetrizableSpace (top (R i).toOver) := fun i => gaussianCompactTestVarietyMetrizable (R i)
  let _ : ∀ i, LocallyPathConnectedSpace (Op (testOpen Y g R a i)) := fun i => gaussianCompactTestOpenPaths _ _
  let _ : ∀ i, StronglyLocallyContractibleSpace (Op (testOpen Y g R a i)) := fun i => gaussianCompactTestOpenContractible _ _
  let _ : ∀ i, MetrizableSpace (Op (testOpen Y g R a i)) := fun i => gaussianCompactTestOpenMetrizable _ _
  let hL := gaussianCompactR4_hasLocalGermBasis Y g hC
  let hQ := gaussianOddCoefficientLocalSystem Y g hC hM
  have hFin (i : I) := projectiveSurfaceFamily_fourthDirectImage_finiteMonodromy
    (R i) (F Y R a i) (V g) (hDom i) (hDim i) (S g) (hS i)
    (gaussianPrincipalAnalyticParameter_eq_schemeAnalyticOpen g) s frame finite
  choose hN hn using hFin
  have hK := hKer hN
  have hSurj : Function.Surjective ((ST s).map (q Y g)).hom := by
    let _ : Epi (q Y g) := by
      change Epi (Limits.factorThruImage _)
      infer_instance
    let _ : (ST s).IsLeftAdjoint :=
      (stalkSkyscraperSheafAdjunction (C := ModuleCat.{0} ℚ) s).isLeftAdjoint
    exact (ModuleCat.epi_iff_surjective ((ST s).map (q Y g))).mp inferInstance
  have hQfin := finite_monodromy_of_joint_stalk_tests frame (N Y g R a) hL hN hQ
    (gaussianCompactTestMap Y g R a) (q Y g) hn hSurj hK
  intro x y hy
  apply firstTerm_mem_parabolic_of_joint_compact_betti_pullbacks (f Y) (V g) (testMap Y R a)
    (fun i => map (a i)) (testCommutes Y R a) J (J₀ Y g) (E R) (E₀ Y g R a)
    s frame (q Y g) hL hQ hN hn hQfin hK x y
  · exact firstStep_eq_compactToOpen_of_totalRestriction (f Y) (V g) J x y hy
  · intro i t
    exact compactThreefoldFamily_degreeFive_germs_zero (R i) (hDim i) (F Y R a i) (hDom i)
      (S g) (hS i) (hBasis i) (pullback (a i) 5 x) t

#print axioms gaussianCompactParabolicReadout_of_tests
#print axioms gaussianCompactTestMap_pairing_zero

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
