import MumfordUpstream.GaussianQuotientFamily
import MumfordUpstream.GaussianPrincipalParameterPoints
import MumfordUpstream.RationalDirectImageOpenBaseChange
import MumfordUpstream.PuncturedPlaneHomeomorphicLeray

/-! The two open total spaces used by the compact Gaussian Leray
argument and the actual sign morphism over the original parameter. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Set TopologicalSpace Polynomial
open Mumford.Cubic
open Mumford.PuncturedPlaneLocalSystem Mumford.AffinePunctureCover Mumford.FiberBettiStalk
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.RationalLerayEdgeNaturality
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.RationalDirectImageOpenBaseChange
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open Metric

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private abbrev B := schemeComplexPointsFunctor.obj compactPeriodParameterLine
private abbrev W {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) :=
  schemeComplexPointsFunctor.obj Y.W.toOver

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p)

abbrev gaussianAnalyticParameter : W Y ⟶ B :=
  schemeComplexPointsFunctor.map Y.parameter

abbrev gaussianAnalyticSign : W Y ⟶ W Y :=
  schemeComplexPointsFunctor.map Y.sign

theorem gaussianAnalyticSign_over :
    gaussianAnalyticSign Y ≫ gaussianAnalyticParameter Y = gaussianAnalyticParameter Y := by
  rw [← Functor.map_comp]
  exact congrArg schemeComplexPointsFunctor.map Y.signParameter

private theorem gaussianAnalyticSign_square :
    gaussianAnalyticSign Y ≫ gaussianAnalyticSign Y = 𝟙 _ := by
  rw [← Functor.map_comp,Y.signSquare]
  exact schemeComplexPointsFunctor.map_id _

variable (g : ℂ[X])

abbrev gaussianPrincipalTotalOpen : Opens (W Y) :=
  (Opens.map (gaussianAnalyticParameter Y)).obj (gaussianPrincipalAnalyticParameter g)

abbrev gaussianPrincipalTotalSpace :=
  (Opens.toTopCat (W Y)).obj (gaussianPrincipalTotalOpen Y g)

abbrev gaussianPrincipalRestrictedMap :
    gaussianPrincipalTotalSpace Y g ⟶ (Opens.toTopCat B).obj (gaussianPrincipalAnalyticParameter g) :=
  restrictedMap (gaussianAnalyticParameter Y) (gaussianPrincipalAnalyticParameter g)

private theorem principalSign_mem (x : gaussianPrincipalTotalSpace Y g) :
    gaussianAnalyticSign Y x.1 ∈ gaussianPrincipalTotalOpen Y g := by
  change gaussianAnalyticParameter Y (gaussianAnalyticSign Y x.1) ∈ gaussianPrincipalAnalyticParameter g
  have h := ConcreteCategory.congr_hom (gaussianAnalyticSign_over Y) x.1
  change gaussianAnalyticParameter Y (gaussianAnalyticSign Y x.1) = gaussianAnalyticParameter Y x.1 at h
  rw [h]
  exact x.2

/-- Restrict the genuine covering involution to the principal parameter
open in the compact family. -/
def gaussianPrincipalRestrictedSign : gaussianPrincipalTotalSpace Y g ⟶ gaussianPrincipalTotalSpace Y g :=
  TopCat.ofHom ⟨fun x => ⟨gaussianAnalyticSign Y x.1,principalSign_mem Y g x⟩,
    ((gaussianAnalyticSign Y).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem gaussianPrincipalRestrictedSign_comm :
    gaussianPrincipalRestrictedSign Y g ≫ (gaussianPrincipalTotalOpen Y g).inclusion' =
      (gaussianPrincipalTotalOpen Y g).inclusion' ≫ gaussianAnalyticSign Y := rfl

theorem gaussianPrincipalRestrictedSign_over :
    gaussianPrincipalRestrictedSign Y g ≫ gaussianPrincipalRestrictedMap Y g =
      gaussianPrincipalRestrictedMap Y g := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact ConcreteCategory.congr_hom (gaussianAnalyticSign_over Y) x.1

theorem gaussianPrincipalRestrictedSign_isOpenEmbedding :
    Topology.IsOpenEmbedding (gaussianPrincipalRestrictedSign Y g) := by
  let s := gaussianPrincipalRestrictedSign Y g
  have h (x : gaussianPrincipalTotalSpace Y g) : s (s x) = x := by
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (gaussianAnalyticSign_square Y) x.1
  let e : gaussianPrincipalTotalSpace Y g ≃ₜ gaussianPrincipalTotalSpace Y g :=
    ⟨⟨s,s,h,h⟩,s.hom.continuous,s.hom.continuous⟩
  exact e.isOpenEmbedding

/-- The native open of the compact quotient specified by the branch-free
Weierstrass chart. -/
def gaussianCompactMarkedOpen : Opens (W Y) := by
  let : IsOpenImmersion Y.openChart.left := Y.chartOpen
  exact ⟨Set.range (schemeComplexPoints.map Y.openChart),
    (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion Y.openChart).isOpen_range⟩

abbrev gaussianPrincipalMarkedOpen : Opens (gaussianPrincipalTotalSpace Y g) :=
  (Opens.map (gaussianPrincipalTotalOpen Y g).inclusion').obj (gaussianCompactMarkedOpen Y)

abbrev gaussianPrincipalMarkedInclusion :=
  (gaussianPrincipalMarkedOpen Y g).inclusion'

theorem gaussianPrincipalMarkedInclusion_range_in_compact :
    Set.range ((gaussianPrincipalMarkedInclusion Y g) ≫ (gaussianPrincipalTotalOpen Y g).inclusion') =
      (gaussianPrincipalTotalOpen Y g : Set (W Y)) ∩ (gaussianCompactMarkedOpen Y : Set (W Y)) := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.1.2,y.2⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨⟨⟨x,h₁⟩,h₂⟩, rfl⟩

#print axioms gaussianPrincipalRestrictedSign_over
#print axioms gaussianPrincipalRestrictedSign_isOpenEmbedding
#print axioms gaussianPrincipalMarkedInclusion_range_in_compact

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _

private abbrev S (g : ℂ[X]) := (Opens.toTopCat B).obj (gaussianPrincipalAnalyticParameter g)

/-- The native affine Leray identification over an actual principal
parameter open. For the marked complement, use the local product
charts for a smooth proper family with a relative SNC boundary. -/
theorem gaussianPrincipalAffineFirstStep_isIso (g : ℂ[X]) (hg : g ≠ 0)
    {X : TopCat.{0}} (f : X ⟶ S g)
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (I : InjectiveResolution (constantRationalSheaf X)) (q : ℕ) (hq : 1 ≤ q)
    (hChart : ∀ (t : S g) (V : Opens (S g)), t ∈ V → ∃ (U : Opens (S g)),
      t ∈ U ∧ U ≤ V ∧ _root_.IsPreconnected (U : Set (S g)) ∧
      ∀ y (hy : y ∈ U), Nonempty (ProductChart f y U hy)) :
    IsIso ((firstStepToDegreeOne (S g) (q : ℤ)).app (directImageConstant f)) := by
  let : Finite {z : ℂ // g.eval z = 0} := finite_gaussianPrincipalParameterExcluded g hg
  obtain ⟨P,⟨e⟩⟩ := exists_gaussianPrincipalAnalyticPuncturedPlane g hg
  let : StronglyLocallyContractibleSpace (ℝ × ℝ) :=
    StronglyLocallyContractibleSpace.of_bases (fun x => Metric.nhds_basis_ball)
      (fun x r hr => (convex_ball x r).contractibleSpace ⟨x, Metric.mem_ball_self hr⟩)
  let : StronglyLocallyContractibleSpace (puncturedPlane P) :=
    (puncturedPlane_isOpen P).stronglyLocallyContractibleSpace
  let : LocallyPathConnectedSpace (puncturedPlane P) :=
    (puncturedPlane_isOpen P).locallyPathConnectedSpace
  let h : S g ≃ₜ puncturedPlane P := e
  let : StronglyLocallyContractibleSpace (S g) := h.isOpenEmbedding.stronglyLocallyContractibleSpace
  let : LocallyPathConnectedSpace (S g) := h.isOpenEmbedding.locallyPathConnectedSpace
  exact affineFirstStep_isIso_of_homeomorph P h f I q hq hChart

#print axioms gaussianPrincipalAffineFirstStep_isIso

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
