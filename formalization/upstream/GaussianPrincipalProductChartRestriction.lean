import MumfordUpstream.ContractibleProductChartOpenBaseChange

/-! The original compact and marked Gaussian families retain their
product charts when the principal parameter open is shrunk. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open CategoryTheory Set TopologicalSpace Topology
open Mumford.Cubic
open MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open scoped Polynomial

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

private def openInclusion {X : TopCat.{0}} {U V : Opens X} (h : U ≤ V) :
    TopCat.of U ⟶ TopCat.of V :=
  TopCat.ofHom ⟨fun x => ⟨x.1,h x.2⟩,continuous_subtype_val.subtype_mk _⟩

private theorem openInclusion_isOpenEmbedding {X : TopCat.{0}} {U V : Opens X} (h : U ≤ V) :
    IsOpenEmbedding (openInclusion h) :=
  V.isOpenEmbedding.of_comp _ U.isOpenEmbedding

theorem gaussianPrincipalAnalyticParameter_le_of_dvd {d g : ℂ[X]} (h : d ∣ g) :
    gaussianPrincipalAnalyticParameter g ≤ gaussianPrincipalAnalyticParameter d := by
  obtain ⟨k,rfl⟩ := h
  change range (schemeComplexPoints.map (gaussianPrincipalParameterOpenOver (d*k))) ⊆
    range (schemeComplexPoints.map (gaussianPrincipalParameterOpenOver d))
  rw [gaussianPrincipalParameterOpenOver_pointRange,gaussianPrincipalParameterOpenOver_pointRange]
  apply image_mono
  intro c hc
  change (d*k).eval c ≠ 0 at hc
  rw [Polynomial.eval_mul,mul_ne_zero_iff] at hc
  exact hc.1

variable {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) {d g : ℂ[X]} (hdg : d ∣ g)

private abbrev B := schemeComplexPointsFunctor.obj compactPeriodParameterLine
private abbrev W := schemeComplexPointsFunctor.obj Y.W.toOver

private abbrev baseInclusion :
    (Opens.toTopCat B).obj (gaussianPrincipalAnalyticParameter g) ⟶
      (Opens.toTopCat B).obj (gaussianPrincipalAnalyticParameter d) :=
  @openInclusion B (gaussianPrincipalAnalyticParameter g) (gaussianPrincipalAnalyticParameter d)
    (gaussianPrincipalAnalyticParameter_le_of_dvd hdg)

include hdg in
private theorem totalOpen_le : gaussianPrincipalTotalOpen Y g ≤ gaussianPrincipalTotalOpen Y d :=
  fun _ hx => gaussianPrincipalAnalyticParameter_le_of_dvd hdg hx

private abbrev totalInclusion : gaussianPrincipalTotalSpace Y g ⟶ gaussianPrincipalTotalSpace Y d :=
  @openInclusion (W Y) (gaussianPrincipalTotalOpen Y g) (gaussianPrincipalTotalOpen Y d) (totalOpen_le Y hdg)

private def markedInclusion :
    TopCat.of (gaussianPrincipalMarkedOpen Y g) ⟶ TopCat.of (gaussianPrincipalMarkedOpen Y d) :=
  TopCat.ofHom ⟨fun x => ⟨totalInclusion Y hdg x.1,x.2⟩,
    ((totalInclusion Y hdg).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

private theorem markedInclusion_isOpenEmbedding : IsOpenEmbedding (markedInclusion Y hdg) := by
  apply (gaussianPrincipalMarkedOpen Y d).isOpenEmbedding.of_comp
  exact (@openInclusion_isOpenEmbedding (W Y) (gaussianPrincipalTotalOpen Y g)
    (gaussianPrincipalTotalOpen Y d) (totalOpen_le Y hdg)).comp
    (gaussianPrincipalMarkedOpen Y g).isOpenEmbedding

private theorem total_square :
    totalInclusion Y hdg ≫ gaussianPrincipalRestrictedMap Y d =
      gaussianPrincipalRestrictedMap Y g ≫ baseInclusion hdg := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  rfl

private theorem marked_square :
    markedInclusion Y hdg ≫ (gaussianPrincipalMarkedInclusion Y d ≫ gaussianPrincipalRestrictedMap Y d) =
      (gaussianPrincipalMarkedInclusion Y g ≫ gaussianPrincipalRestrictedMap Y g) ≫ baseInclusion hdg := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  rfl

private theorem total_range :
    range (totalInclusion Y hdg) = gaussianPrincipalRestrictedMap Y d ⁻¹' range (baseInclusion hdg) := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨gaussianPrincipalRestrictedMap Y g w,
      (ConcreteCategory.congr_hom (total_square Y hdg) w).symm⟩
  · rintro ⟨s,hs⟩
    have he : s.val = gaussianAnalyticParameter Y x.val := congrArg Subtype.val hs
    have hx : x.val ∈ gaussianPrincipalTotalOpen Y g := by
      change gaussianAnalyticParameter Y x.val ∈ gaussianPrincipalAnalyticParameter g
      exact he ▸ s.property
    exact ⟨⟨x.val,hx⟩,Subtype.ext rfl⟩

private theorem marked_range :
    range (markedInclusion Y hdg) =
      (gaussianPrincipalMarkedInclusion Y d ≫ gaussianPrincipalRestrictedMap Y d) ⁻¹'
        range (baseInclusion hdg) := by
  apply Set.ext
  intro x
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨(gaussianPrincipalMarkedInclusion Y g ≫ gaussianPrincipalRestrictedMap Y g) w,
      (ConcreteCategory.congr_hom (marked_square Y hdg) w).symm⟩
  · rintro ⟨s,hs⟩
    have he : s.val = gaussianAnalyticParameter Y x.val.val := congrArg Subtype.val hs
    have hx : x.val.val ∈ gaussianPrincipalTotalOpen Y g := by
      change gaussianAnalyticParameter Y x.val.val ∈ gaussianPrincipalAnalyticParameter g
      exact he ▸ s.property
    exact ⟨⟨⟨x.val.val,hx⟩,x.property⟩,Subtype.ext (Subtype.ext rfl)⟩

include hdg in
theorem gaussianPrincipalProductCharts_of_dvd
    (hCompact : ContractibleProductChartBasis (gaussianPrincipalRestrictedMap Y d))
    (hMarked : ContractibleProductChartBasis
      (gaussianPrincipalMarkedInclusion Y d ≫ gaussianPrincipalRestrictedMap Y d)) :
    ContractibleProductChartBasis (gaussianPrincipalRestrictedMap Y g) ∧
      ContractibleProductChartBasis
        (gaussianPrincipalMarkedInclusion Y g ≫ gaussianPrincipalRestrictedMap Y g) := by
  let hb := @openInclusion_isOpenEmbedding B (gaussianPrincipalAnalyticParameter g)
    (gaussianPrincipalAnalyticParameter d) (gaussianPrincipalAnalyticParameter_le_of_dvd hdg)
  let ha := @openInclusion_isOpenEmbedding (W Y) (gaussianPrincipalTotalOpen Y g)
    (gaussianPrincipalTotalOpen Y d) (totalOpen_le Y hdg)
  exact ⟨ContractibleProductChartBasis.of_open_baseChange (totalInclusion Y hdg) (baseInclusion hdg)
    ha.isEmbedding hb
    (total_square Y hdg) (total_range Y hdg) hCompact,
    ContractibleProductChartBasis.of_open_baseChange (markedInclusion Y hdg) (baseInclusion hdg)
      (markedInclusion_isOpenEmbedding Y hdg).isEmbedding hb
      (marked_square Y hdg) (marked_range Y hdg) hMarked⟩

/-- Inclusions of the nested principal parameter opens and their two
inverse-image families. -/
abbrev gaussianPrincipalParameterInclusionOfDvd := baseInclusion hdg
abbrev gaussianPrincipalTotalInclusionOfDvd := totalInclusion Y hdg
abbrev gaussianPrincipalMarkedInclusionOfDvd := markedInclusion Y hdg

theorem gaussianPrincipalTotalInclusionOfDvd_square :
    gaussianPrincipalTotalInclusionOfDvd Y hdg ≫ gaussianPrincipalRestrictedMap Y d =
      gaussianPrincipalRestrictedMap Y g ≫ gaussianPrincipalParameterInclusionOfDvd hdg :=
  total_square Y hdg

theorem gaussianPrincipalMarkedInclusionOfDvd_square :
    gaussianPrincipalMarkedInclusionOfDvd Y hdg ≫
        (gaussianPrincipalMarkedInclusion Y d ≫ gaussianPrincipalRestrictedMap Y d) =
      (gaussianPrincipalMarkedInclusion Y g ≫ gaussianPrincipalRestrictedMap Y g) ≫
        gaussianPrincipalParameterInclusionOfDvd hdg :=
  marked_square Y hdg

theorem gaussianPrincipalTotalInclusionOfDvd_range :
    range (gaussianPrincipalTotalInclusionOfDvd Y hdg) =
      gaussianPrincipalRestrictedMap Y d ⁻¹' range (gaussianPrincipalParameterInclusionOfDvd hdg) :=
  total_range Y hdg

theorem gaussianPrincipalMarkedInclusionOfDvd_range :
    range (gaussianPrincipalMarkedInclusionOfDvd Y hdg) =
      (gaussianPrincipalMarkedInclusion Y d ≫ gaussianPrincipalRestrictedMap Y d) ⁻¹'
        range (gaussianPrincipalParameterInclusionOfDvd hdg) :=
  marked_range Y hdg

theorem gaussianPrincipalParameterInclusionOfDvd_isOpenEmbedding :
    IsOpenEmbedding (gaussianPrincipalParameterInclusionOfDvd hdg) :=
  @openInclusion_isOpenEmbedding B (gaussianPrincipalAnalyticParameter g)
    (gaussianPrincipalAnalyticParameter d) (gaussianPrincipalAnalyticParameter_le_of_dvd hdg)

theorem gaussianPrincipalTotalInclusionOfDvd_isOpenEmbedding :
    IsOpenEmbedding (gaussianPrincipalTotalInclusionOfDvd Y hdg) :=
  @openInclusion_isOpenEmbedding (W Y) (gaussianPrincipalTotalOpen Y g)
    (gaussianPrincipalTotalOpen Y d) (totalOpen_le Y hdg)

theorem gaussianPrincipalMarkedInclusionOfDvd_isOpenEmbedding :
    IsOpenEmbedding (gaussianPrincipalMarkedInclusionOfDvd Y hdg) :=
  markedInclusion_isOpenEmbedding Y hdg

#print axioms gaussianPrincipalProductCharts_of_dvd

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
