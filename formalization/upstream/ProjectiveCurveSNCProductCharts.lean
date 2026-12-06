import MumfordUpstream.GaussianRestrictedSchemePoints
import MumfordUpstream.GaussianEquivariantSNCBoundary
import MumfordUpstream.PuncturedPlaneHomeomorphicLeray
import MumfordUpstream.CurveFibreClassCartesianContinuation
import Mumford.PrincipalCurveOpenShrink

/-! The relative normal crossings boundary gives local product charts
on both the compact family and its marked complement. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Set TopologicalSpace
open Mumford.Betti Mumford.Cubic Mumford.FiberBettiStalk
open Mumford.CurveFiberStalk (HasBasePreservingProductCharts)
open Mumford.RationalLerayEdgeNaturality
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.RationalDirectImageOpenBaseChange
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

private abbrev CS := Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev B := compactPeriodParameterLine

def ContractibleProductChartBasis {X S : TopCat.{0}} (f : X ⟶ S) : Prop :=
  ∀ (s : S) (V : Opens S), s ∈ V → ∃ (U : Opens S), s ∈ U ∧ U ≤ V ∧
    _root_.IsPreconnected (U : Set S) ∧ ∀ y (hy : y ∈ U), Nonempty (ProductChart f y U hy)

private abbrev topo := schemeComplexPointsFunctor.obj
private abbrev map {X Y : CS} (f : X ⟶ Y) := schemeComplexPointsFunctor.map f

private def markedOpen {A : CS} {W : Variety} (i : A ⟶ W.toOver) (hI : IsOpenImmersion i.left) :
    Opens (topo W.toOver) :=
  ⟨range (schemeComplexPoints.map i),
    haveI := hI
    (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion i).isOpen_range⟩

private abbrev totalOpen {W : Variety} (f : W.toOver ⟶ B) (V : Opens (topo B)) := (Opens.map (map f)).obj V

private abbrev markedTotalOpen {A : CS} {W : Variety} (f : W.toOver ⟶ B) (i : A ⟶ W.toOver)
    (hI : IsOpenImmersion i.left) (V : Opens (topo B)) :=
  (Opens.map (totalOpen f V).inclusion').obj (markedOpen i hI)

private def stratifiedSmoothOrAbsent (U : B.left.Opens) {W : Variety} (f : W.toOver ⟶ B) : Prop :=
  IsProper (f.left ∣_ U) ∧ (DenseRange f.left → Smooth (f.left ∣_ U)) ∧
    (¬ DenseRange f.left → Disjoint (range f.left) (U : Set B.left))

/-- Thom's first isotopy lemma for the strata of a relative simple
normal crossings divisor in a smooth proper family over a curve.
Its hypotheses describe the entire boundary and its intersections. -/
def ProjectiveSNCIsotopy : Prop :=
  ∀ {A : CS} (W : Variety) (f : W.toOver ⟶ B) (i : A ⟶ W.toOver) (hI : IsOpenImmersion i.left)
    (D : CompactSNCBoundary W i) (U : B.left.Opens) (V : Opens (topo B))
    (_ : V = OAI.AlgebraicGeometry.Cycles.Functoriality.AnalyticRestriction.Construction.schemeAnalyticOpen B U)
    (_ : Smooth (f.left ∣_ U)) (_ : IsProper (f.left ∣_ U))
    (_ : ∀ j, stratifiedSmoothOrAbsent U (D.inclusion j ≫ f))
    (_ : ∀ (s : Finset (Fin D.count)) (hs : s.Nonempty) (j : Fin (D.intersections s hs).count),
      let L := D.intersections s hs
      let π : (L.piece j).toOver ⟶ W.toOver := Over.homMk
        (L.inclusion j ≫ (divisorIntersectionIdeal D.component D.inclusion s).subschemeι) (L.overBase j)
      stratifiedSmoothOrAbsent U (π ≫ f)),
    ContractibleProductChartBasis (restrictedMap (map f) V) ∧
      ContractibleProductChartBasis ((markedTotalOpen f i hI V).inclusion' ≫ restrictedMap (map f) V) ∧
      HasBasePreservingProductCharts (restrictedMap (map f) V)

theorem gaussianSNC_principalProductCharts (isotopy : ProjectiveSNCIsotopy)
    {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p)
    (D : CompactSNCBoundary Y.W Y.openChart) (smooth : GenericSmoothnessOverComplexProjectiveLine) :
    ∃ (g : ℂ[X]), g ≠ 0 ∧ Polynomial.X ∣ g ∧
      ContractibleProductChartBasis (gaussianPrincipalRestrictedMap Y g) ∧
      ContractibleProductChartBasis (gaussianPrincipalMarkedInclusion Y g ≫ gaussianPrincipalRestrictedMap Y g) ∧
      HasBasePreservingProductCharts (gaussianPrincipalRestrictedMap Y g) := by
  obtain ⟨g,hg,hX,hSmooth,hProper,hEach⟩ := D.exists_smoothProperHorizontalPrincipalOpen smooth
  have he := gaussianPrincipalAnalyticParameter_eq_schemeAnalyticOpen g
  have h := isotopy Y.W Y.parameter Y.openChart Y.chartOpen D (gaussianPrincipalParameterOpen g).opensRange
    (gaussianPrincipalAnalyticParameter g) he hSmooth hProper
    (fun j => hEach (some (.inl j))) (fun s hs j => hEach (some (.inr ⟨⟨s,hs⟩,j⟩)))
  exact ⟨g,hg,hX,h.1,h.2⟩

/-- These are the same algebraic restrictions under divisibility of the
defining polynomials. -/
theorem gaussianPrincipalParameterOpen_le_of_dvd {d g : ℂ[X]} (h : d ∣ g) :
    (gaussianPrincipalParameterOpen g).opensRange ≤ (gaussianPrincipalParameterOpen d).opensRange := by
  obtain ⟨q,rfl⟩ := h
  change range (gaussianPrincipalParameterOpen (d * q)) ⊆ range (gaussianPrincipalParameterOpen d)
  rw [gaussianPrincipalParameterOpen_range,gaussianPrincipalParameterOpen_range]
  exact Set.image_mono (PrimeSpectrum.basicOpen_mul_le_left d q)

/-- Impose further finite exclusions before invoking the isotopy
lemma. Smoothness, properness, and absence of vertical strata persist
on the smaller algebraic open. -/
theorem gaussianSNC_principalProductCharts_avoiding (isotopy : ProjectiveSNCIsotopy)
    {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p)
    (D : CompactSNCBoundary Y.W Y.openChart) (smooth : GenericSmoothnessOverComplexProjectiveLine)
    (d : ℂ[X]) (hd : d ≠ 0) (bad : Set ℂ) (hbad : bad.Finite) :
    ∃ (g : ℂ[X]), g ≠ 0 ∧ d ∣ g ∧ Polynomial.X ∣ g ∧
      (∀ c, g.eval c ≠ 0 → c ∉ bad) ∧
      Smooth (Y.parameter.left ∣_ (gaussianPrincipalParameterOpen g).opensRange) ∧
      ContractibleProductChartBasis (gaussianPrincipalRestrictedMap Y g) ∧
      ContractibleProductChartBasis (gaussianPrincipalMarkedInclusion Y g ≫ gaussianPrincipalRestrictedMap Y g) ∧
      HasBasePreservingProductCharts (gaussianPrincipalRestrictedMap Y g) := by
  obtain ⟨e,he,hX,hSmooth,hProper,hEach⟩ := D.exists_smoothProperHorizontalPrincipalOpen smooth
  obtain ⟨g,hg,heg,hAvoid⟩ := Mumford.exists_principalOpen_shrink_finite (e * d) (mul_ne_zero he hd) bad hbad
  have hD : d ∣ g := (dvd_mul_left d e).trans heg
  have hE : e ∣ g := (dvd_mul_right e d).trans heg
  have hLe := gaussianPrincipalParameterOpen_le_of_dvd hE
  let U := (gaussianPrincipalParameterOpen g).opensRange
  have hS : Smooth (Y.parameter.left ∣_ U) := smooth_restrict_le Y.parameter.left hLe hSmooth
  have hP {T : Variety} (f : T.toOver ⟶ B)
      (hf : IsProper (f.left ∣_ (gaussianPrincipalParameterOpen e).opensRange)) :
      IsProper (f.left ∣_ U) := by
    let V := (gaussianPrincipalParameterOpen e).opensRange
    let r := V.ι ⁻¹ᵁ U
    have heq : V.ι ''ᵁ r = U := by
      change V.ι ''ᵁ (V.ι ⁻¹ᵁ U) = U
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf,Scheme.Opens.opensRange_ι,inf_eq_right.mpr hLe]
    apply (MorphismProperty.arrow_mk_iso_iff (P := @IsProper)
      (morphismRestrictRestrict f.left V r ≪≫ morphismRestrictEq f.left heq)).mp
    exact MorphismProperty.of_isPullback (P := @IsProper) (isPullback_morphismRestrict (f.left ∣_ V) r).flip hf
  have hAll (i : D.Index) : stratifiedSmoothOrAbsent U (D.parameter i) := by
    obtain ⟨h₁,h₂,h₃⟩ := hEach i
    exact ⟨hP (D.parameter i) h₁,fun h => smooth_restrict_le _ hLe (h₂ h),fun h => (h₃ h).mono_right hLe⟩
  have h := isotopy Y.W Y.parameter Y.openChart Y.chartOpen D U (gaussianPrincipalAnalyticParameter g)
    (gaussianPrincipalAnalyticParameter_eq_schemeAnalyticOpen g) hS (hP Y.parameter hProper)
    (fun j => hAll (some (.inl j))) (fun s hs j => hAll (some (.inr ⟨⟨s,hs⟩,j⟩)))
  exact ⟨g,hg,hD,hX.trans hE,fun c hc => ((hAvoid c).mp hc).2,hS,h.1,h.2⟩

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _

/-- The degree-five affine Leray identification on the actual marked
complement. Both source topology and choice of coefficient resolution
are obtained from the compact model and its literal open embeddings. -/
theorem gaussianMarkedAffineFirstStep_isIso {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p)
    (g : ℂ[X]) (hg : g ≠ 0)
    (h : ContractibleProductChartBasis (gaussianPrincipalMarkedInclusion Y g ≫ gaussianPrincipalRestrictedMap Y g)) :
    IsIso ((firstStepToDegreeOne (TopCat.of (gaussianPrincipalAnalyticParameter g)) 4).app
      (directImageConstant (gaussianPrincipalMarkedInclusion Y g ≫ gaussianPrincipalRestrictedMap Y g))) := by
  let W := topo Y.W.toOver
  let : StronglyLocallyContractibleSpace W :=
    ChartLocalContractible.stronglyLocallyContractibleSpace_of_chartedSpace Y.W.analyticModel Y.W.analyticSpace
  let T := TopCat.of (gaussianPrincipalMarkedOpen Y g)
  have hi : Topology.IsOpenEmbedding
      ((gaussianPrincipalMarkedInclusion Y g) ≫ (gaussianPrincipalTotalOpen Y g).inclusion') :=
    (gaussianPrincipalTotalOpen Y g).isOpenEmbedding.comp (gaussianPrincipalMarkedOpen Y g).isOpenEmbedding
  let : StronglyLocallyContractibleSpace T := hi.stronglyLocallyContractibleSpace
  let : LocallyPathConnectedSpace T := inferInstance
  let : MetrizableSpace W := inferInstanceAs (MetrizableSpace Y.W.analyticSpace)
  let : MetrizableSpace T := hi.isEmbedding.metrizableSpace
  exact gaussianPrincipalAffineFirstStep_isIso g hg _ (injectiveResolution (constantRationalSheaf T)) 4 (by decide) h

#print axioms gaussianSNC_principalProductCharts
#print axioms gaussianSNC_principalProductCharts_avoiding
#print axioms gaussianMarkedAffineFirstStep_isIso

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
