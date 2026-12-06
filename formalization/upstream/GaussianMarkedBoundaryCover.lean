import MumfordUpstream.GaussianEquivariantSNCBoundary
import MumfordUpstream.GaussianMarkedRestrictedFamily
import MumfordUpstream.ClosedImmersionComplexPointRange
import MumfordUpstream.GaussianCompactBoundaryCorrection
import MumfordUpstream.BettiRestrictionClosedSupport

/-! The actual support left by a compact correction is covered by the
projective boundary and the components of the omitted fibres. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Set
open Mumford.Cubic Mumford.Betti
open Mumford.Coniveau (geometricConiveau ProjectiveBoundaryLocalizationDegreeFive
  mem_supportedCohomology_compl_range_of_Betti_restrict_zero)
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.GaussianAuxiliaryCurves
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p)

private abbrev base := schemeComplexPoints compactPeriodParameterLine
private abbrev f := schemeComplexPoints.map Y.parameter
private abbrev WTop := schemeComplexPointsFunctor.obj Y.W.toOver
private abbrev K (g : ℂ[X]) : Set (WTop Y) :=
  range ((gaussianPrincipalMarkedInclusion Y g) ≫ (gaussianPrincipalTotalOpen Y g).inclusion')

theorem gaussianMarkedSNCBoundary_points
    (D : CompactSNCBoundary Y.W Y.openChart) :
    (range (schemeComplexPoints.map Y.openChart))ᶜ = ⋃ a, range (pointsMap (D.inclusion a)) := by
  let : IsOpenImmersion Y.openChart.left := Y.chartOpen
  rw [schemeComplexPoints.range_map_of_isOpenImmersion]
  ext x
  change x.underlying ∉ range Y.openChart.left ↔ _
  have h : x.underlying ∉ range Y.openChart.left ↔ x.underlying ∈ ⋃ a, range (D.inclusion a).left :=
    Iff.of_eq (congrArg (fun s : Set Y.W.carrier => x.underlying ∈ s) D.boundary)
  rw [h,mem_iUnion,mem_iUnion]
  apply exists_congr
  intro a
  let : IsClosedImmersion (D.inclusion a).left := D.closedInclusion a
  change _ ↔ x ∈ range (schemeComplexPoints.map (D.inclusion a))
  rw [schemeComplexPoints_range_closedImmersion]
  rfl

theorem gaussianSNCBoundary_component_avoids_open
    (D : CompactSNCBoundary Y.W Y.openChart) (a : Fin D.count) (x : (D.component a).analyticSpace) :
    pointsMap (D.inclusion a) x ∉ range (schemeComplexPoints.map Y.openChart) := by
  show pointsMap (D.inclusion a) x ∈ (range (schemeComplexPoints.map Y.openChart))ᶜ
  rw [gaussianMarkedSNCBoundary_points Y D, mem_iUnion]
  exact ⟨a,x,rfl⟩

variable (g : ℂ[X])

/-- This equality uses the actual marked and projective parameter opens.
In particular it records the fibre at infinity among the deleted fibres. -/
theorem gaussianPrincipalMarkedBoundary_split :
    (K Y g)ᶜ = (range (schemeComplexPoints.map Y.openChart))ᶜ ∪
      f Y ⁻¹' (gaussianPrincipalAnalyticParameter g : Set base)ᶜ := by
  have hK : K Y g = (gaussianPrincipalTotalOpen Y g).carrier ∩ (gaussianCompactMarkedOpen Y).carrier :=
    gaussianPrincipalMarkedInclusion_range_in_compact Y g
  rw [hK]
  ext x
  change (¬(f Y x ∈ gaussianPrincipalAnalyticParameter g ∧ x ∈ range (schemeComplexPoints.map Y.openChart))) ↔
    (x ∉ range (schemeComplexPoints.map Y.openChart) ∨ f Y x ∉ gaussianPrincipalAnalyticParameter g)
  tauto

/-- Smooth projective covers of the underlying components of the finitely
many removed parameter fibres. -/
structure VerticalBoundaryCover (W : Variety) (openPoints deletedFibrePoints : Set W.analyticSpace) where
  count : ℕ
  component : Fin count → Variety
  inclusion : ∀ a, (component a).toOver ⟶ W.toOver
  proper : ∀ a, IsProper (inclusion a).left
  dimension : ∀ a, (component a).complexDimension = 4
  covers : deletedFibrePoints ⊆ ⋃ a, range (pointsMap (inclusion a))
  componentProperty : ∀ a,
    (∀ x, pointsMap (inclusion a) x ∉ openPoints) ∨
    geometricConiveau (component a) 1 3 = ⊤

abbrev GaussianVerticalCover := VerticalBoundaryCover Y.W (range (schemeComplexPoints.map Y.openChart))
  (f Y ⁻¹' (gaussianPrincipalAnalyticParameter g : Set base)ᶜ)

theorem gaussianPrincipalMarkedBoundary_cover (D : CompactSNCBoundary Y.W Y.openChart)
    (hW : Y.W.complexDimension = 5) (V : GaussianVerticalCover Y g) :
    ∃ (k : ℕ) (E : Fin k → Variety) (j : ∀ i, (E i).toOver ⟶ Y.W.toOver),
      (K Y g)ᶜ ⊆ ⋃ i, range (pointsMap (j i)) ∧
      (∀ i, IsProper (j i).left) ∧ (∀ i, 3 + 5 = 2 * (E i).complexDimension) ∧
      (∀ i, (∀ x, pointsMap (j i) x ∉ range (schemeComplexPoints.map Y.openChart)) ∨
        geometricConiveau (E i) 1 3 = ⊤) := by
  let E : Fin D.count ⊕ Fin V.count → Variety := Sum.elim D.component V.component
  let j : ∀ i, (E i).toOver ⟶ Y.W.toOver := Sum.rec D.inclusion V.inclusion
  let e : Fin (D.count + V.count) ≃ Fin D.count ⊕ Fin V.count := finSumFinEquiv.symm
  have hProper (i : Fin D.count ⊕ Fin V.count) : IsProper (j i).left := by
    cases i with
    | inl a =>
      let : IsClosedImmersion (D.inclusion a).left := D.closedInclusion a
      exact inferInstanceAs (IsProper (D.inclusion a).left)
    | inr a => exact V.proper a
  have hDim (i : Fin D.count ⊕ Fin V.count) : 3 + 5 = 2 * (E i).complexDimension := by
    cases i with
    | inl a =>
      have hD := D.codimOne a
      rw [hW] at hD
      change 3 + 5 = 2 * (D.component a).complexDimension
      omega
    | inr a =>
      change 3 + 5 = 2 * (V.component a).complexDimension
      rw [V.dimension]
  have hComponent (i : Fin D.count ⊕ Fin V.count) :
      (∀ x, pointsMap (j i) x ∉ range (schemeComplexPoints.map Y.openChart)) ∨
        geometricConiveau (E i) 1 3 = ⊤ := by
    cases i with
    | inl a => exact Or.inl (gaussianSNCBoundary_component_avoids_open Y D a)
    | inr a => exact V.componentProperty a
  refine ⟨D.count + V.count,E ∘ e,fun i => j (e i),?_,fun i => hProper (e i),fun i => hDim (e i),fun i => hComponent (e i)⟩
  · rw [gaussianPrincipalMarkedBoundary_split]
    intro x hx
    have ht : x ∈ ⋃ i, range (pointsMap (j i)) := by
      rcases hx with h | h
      · rw [gaussianMarkedSNCBoundary_points Y D,mem_iUnion] at h
        obtain ⟨a,ha⟩ := h
        exact mem_iUnion.mpr ⟨Sum.inl a,ha⟩
      · obtain ⟨a,ha⟩ := mem_iUnion.mp (V.covers h)
        exact mem_iUnion.mpr ⟨Sum.inr a,ha⟩
    obtain ⟨a,ha⟩ := mem_iUnion.mp ht
    have he : x ∈ range (pointsMap (j (e (e.symm a)))) :=
      (e.apply_symm_apply a).symm ▸ ha
    exact mem_iUnion.mpr ⟨e.symm a,he⟩

/-- Send an odd compact class into coniveau two modulo the projection
kernel by correcting its restriction to the marked total space. -/
theorem gaussianTrace_odd_le_of_markedCorrections
    (hp : Function.Injective p) (G : GaussianEquivariantTraceGraph p hp Y)
    (D : CompactSNCBoundary Y.W Y.openChart) (V : GaussianVerticalCover Y g)
    (moving : GeometricConiveauPullbackInDegreeFive) (localization : ProjectiveBoundaryLocalizationDegreeFive)
    (proj adjoint : Module.End ℚ ((gaussianCompactBettiProduct p hp).rationalCohomology 5))
    (hAdj : ∀ a c, pairing _ 5 5 G.productDimension (proj a) c =
      pairing _ 5 5 G.productDimension a (adjoint c))
    (hIm : ∀ c, adjoint c ∈ Submodule.span ℚ (range
      (fiveFactorCup (gaussianCompactFactor p hp) (gaussianCompactFactorProjection p hp))))
    (hCorrections : ∀ b : Y.odd, ∃ (a : Y.W.rationalCohomology 5),
      a ∈ geometricConiveau Y.W 2 5 ∧
      Functor.singularCohomologyPullback (ModuleCat.of ℚ ℚ)
        ((gaussianPrincipalMarkedInclusion Y g) ≫ (gaussianPrincipalTotalOpen Y g).inclusion') 5 (b.val-a) = 0) :
    Y.odd.map G.trace ≤ geometricConiveau (gaussianCompactBettiProduct p hp) 2 5 ⊔ proj.ker := by
  have hW : Y.W.complexDimension = 5 := by have h := G.quotientDimension; omega
  obtain ⟨k,E,j,hCover,hProper,hDim,hComp⟩ := gaussianPrincipalMarkedBoundary_cover Y g D hW V
  apply gaussianTrace_odd_le_of_localizedCorrections p hp G moving localization proj adjoint hAdj hIm
  intro b
  obtain ⟨a,ha,hZero⟩ := hCorrections b
  let i := (gaussianPrincipalMarkedInclusion Y g) ≫ (gaussianPrincipalTotalOpen Y g).inclusion'
  have hi : Topology.IsOpenEmbedding i :=
    (gaussianPrincipalTotalOpen Y g).isOpenEmbedding.comp (gaussianPrincipalMarkedOpen Y g).isOpenEmbedding
  have hSupport := mem_supportedCohomology_compl_range_of_Betti_restrict_zero Y.W i hi 5 _ hZero
  exact ⟨a,(K Y g)ᶜ,k,E,j,ha,hSupport,hCover,hProper,hDim,hComp⟩

#print axioms gaussianMarkedSNCBoundary_points
#print axioms gaussianPrincipalMarkedBoundary_cover
#print axioms gaussianTrace_odd_le_of_markedCorrections

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
