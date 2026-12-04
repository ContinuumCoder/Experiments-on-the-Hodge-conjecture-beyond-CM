import MumfordUpstream.CubicAmbientOverlapPoints
import MumfordUpstream.CubicAmbientTopology

/-! The actual compact ambient scheme and the compact analytic ambient
space use the same open cover and the same transition on complex points. -/

namespace MumfordUpstream.CubicAlgebraicAmbient

open AlgebraicGeometry CategoryTheory Topology
open CubicAlgebraicBaseProjection CubicProjectiveTopology CubicAmbientTopology
open CubicProjectiveBaseTransition
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.PiExponent.ProjectiveLine

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

abbrev compactAmbientSchemeOver :=
  Over.mk (cubicAmbientProjection ≫ structureMap ℂ)

def ambientChartOver (b : Bool) : affineBaseModelOver ⟶ compactAmbientSchemeOver :=
  Over.homMk (chartImmersion b) (by
    change chartImmersion b ≫ cubicAmbientProjection ≫ structureMap ℂ =
      projectiveStructure chartBase ≫ ambientAffineLine.hom
    rw [cubicAmbientProjection_chart_assoc, baseCoordinateChart, Category.assoc,
      chartMap_structureMap]
    rfl)

instance ambientChartOver_open (b : Bool) : IsOpenImmersion (ambientChartOver b).left :=
  chartImmersion_open b

private def chartPoint (b : Bool) (p : Ambient) : schemeComplexPoints compactAmbientSchemeOver :=
  schemeComplexPoints.map (ambientChartOver b) (affineBaseModelAnalyticProduct.symm p)

abbrev compactAmbientChartPoint := chartPoint

private theorem chartPoint_open (b : Bool) : IsOpenEmbedding (chartPoint b) :=
  (schemeComplexPoints.isOpenEmbedding_map_of_isOpenImmersion (ambientChartOver b)).comp
    affineBaseModelAnalyticProduct.symm.isOpenEmbedding

theorem chartPoint_vector (b : Bool) (h : ℂ) (v : Fibre) (hv : v ≠ 0) :
    (chartPoint b (h, Projectivization.mk ℂ v hv)).left =
      (affineBaseVectorPoint h v hv).left ≫ chartImmersion b := by
  have h := affineBaseModelAnalyticProduct_vectorPoint h v hv
  unfold chartPoint schemeComplexPoints.map
  rw [← h, Homeomorph.symm_apply_apply]
  rfl

private theorem chartPoint_glue (r : OverlapAmbient) :
    chartPoint false ((overlapTransition r).1.val, (overlapTransition r).2) =
      chartPoint true (r.1.val, r.2) := by
  obtain ⟨k, q⟩ := r
  induction q using Projectivization.ind with
  | h v hv =>
    have h := overlapTransition_mk k ⟨v, hv⟩
    change overlapTransition (k, Projectivization.mk ℂ v hv) = _ at h
    rw [h]
    apply Over.OverMorphism.ext
    rw [chartPoint_vector, chartPoint_vector]
    let u : ℂˣ := Units.mk0 k.val k.property
    change (affineBaseVectorPoint (↑u⁻¹ : ℂ) (fibreChange (u : ℂ) v) _).left ≫
      chartImmersion false = (affineBaseVectorPoint (u : ℂ) v hv).left ≫ chartImmersion true
    let x := overlapVectorPoint u v hv
    calc
      _ = (x ≫ overlapToFinite) ≫ chartImmersion false :=
        congrArg (· ≫ chartImmersion false) (overlapVectorPoint_finite u v hv).symm
      _ = x ≫ overlapImmersion :=
        (Category.assoc _ _ _).trans (congrArg (x ≫ ·) (ambientChartOverlap_comm false))
      _ = (x ≫ overlapToInfinity) ≫ chartImmersion true :=
        (congrArg (x ≫ ·) (ambientChartOverlap_comm true).symm).trans (Category.assoc _ _ _).symm
      _ = _ := congrArg (· ≫ chartImmersion true) (overlapVectorPoint_infinity u v hv)

private theorem chartPoint_exact_cross (p q : Ambient) (h : chartPoint false p = chartPoint true q) :
    ∃ r : OverlapAmbient, (r.1.val, r.2) = p ∧
      ((overlapTransition r).1.val, (overlapTransition r).2) = q := by
  obtain ⟨k, q⟩ := q
  induction q using Projectivization.ind with
  | h v hv =>
    let x := chartPoint false p
    let Y := compactAmbientSchemeOver
    let V := Over.mk (overlapImmersion ≫ Y.hom)
    let i : V ⟶ Y := Over.homMk overlapImmersion rfl
    let : IsOpenImmersion i.left := overlapImmersion_open
    have hx : x ∈ Set.range (schemeComplexPoints.map i) := by
      rw [schemeComplexPoints.range_map_of_isOpenImmersion]
      have ht : schemeComplexPoints.underlying x ∈ finiteOpen ⊓ infinityOpen := by
        constructor
        · exact ⟨schemeComplexPoints.underlying (affineBaseModelAnalyticProduct.symm p), rfl⟩
        · rw [show x = chartPoint true (k, Projectivization.mk ℂ v hv) from h]
          exact ⟨schemeComplexPoints.underlying
            (affineBaseModelAnalyticProduct.symm (k, Projectivization.mk ℂ v hv)), rfl⟩
      change schemeComplexPoints.underlying x ∈ overlapImmersion.opensRange
      rwa [overlap_opensRange]
    obtain ⟨a, ha⟩ := hx
    have ha' : a.left ≫ overlapToInfinity = (affineBaseVectorPoint k v hv).left := by
      apply (cancel_mono (chartImmersion true)).mp
      rw [Category.assoc, show overlapToInfinity ≫ chartImmersion true = overlapImmersion from ambientChartOverlap_comm true]
      exact (congrArg Over.Hom.left (ha.trans h)).trans (chartPoint_vector true k v hv)
    have hk := overlapToInfinity_vectorPoint_ne_zero a.left k v hv ha'
    let r : OverlapAmbient := (⟨k, hk⟩, Projectivization.mk ℂ v hv)
    have hp : ((overlapTransition r).1.val, (overlapTransition r).2) = p :=
      (chartPoint_open false).injective ((chartPoint_glue r).trans h.symm)
    refine ⟨overlapTransition r, hp, ?_⟩
    rw [overlapTransition_involutive]

private def rawCompactAmbientPoint : Ambient ⊕ Ambient → schemeComplexPoints compactAmbientSchemeOver :=
  Sum.elim (chartPoint false) (chartPoint true)

private theorem chartPoint_glue_reverse (r : OverlapAmbient) :
    chartPoint false (r.1.val, r.2) =
      chartPoint true ((overlapTransition r).1.val, (overlapTransition r).2) := by
  have h := chartPoint_glue (overlapTransition r)
  rwa [overlapTransition_involutive] at h

private theorem rawCompactAmbientPoint_eq (p q : Ambient ⊕ Ambient) :
    rawCompactAmbientPoint p = rawCompactAmbientPoint q ↔ ambientPointRelation p q := by
  cases p with
  | inl p =>
    cases q with
    | inl q =>
      exact ((chartPoint_open false).injective.eq_iff)
    | inr q =>
      change chartPoint false p = chartPoint true q ↔
        ∃ r : OverlapAmbient, (r.1.val, r.2) = p ∧
          ((overlapTransition r).1.val, (overlapTransition r).2) = q
      refine ⟨chartPoint_exact_cross p q, ?_⟩
      rintro ⟨r, rfl, rfl⟩
      exact chartPoint_glue_reverse r
  | inr p =>
    cases q with
    | inl q =>
      change chartPoint true p = chartPoint false q ↔
        ∃ r : OverlapAmbient, (r.1.val, r.2) = q ∧
          ((overlapTransition r).1.val, (overlapTransition r).2) = p
      refine ⟨fun h => chartPoint_exact_cross q p h.symm, ?_⟩
      rintro ⟨r, rfl, rfl⟩
      exact (chartPoint_glue_reverse r).symm
    | inr q =>
      exact ((chartPoint_open true).injective.eq_iff)

private def compactAmbientPoint : CompactAmbient → schemeComplexPoints compactAmbientSchemeOver :=
  Quotient.lift rawCompactAmbientPoint (fun p q h => (rawCompactAmbientPoint_eq p q).mpr h)

private theorem compactAmbientPoint_surjective : Function.Surjective compactAmbientPoint := by
  intro p
  have h : schemeComplexPoints.underlying p ∈ finiteOpen ⊔ infinityOpen := by
    rw [baseOpens_cover]
    trivial
  change schemeComplexPoints.underlying p ∈ finiteOpen ∨ schemeComplexPoints.underlying p ∈ infinityOpen at h
  rcases h with h | h
  · have he : p ∈ Set.range (schemeComplexPoints.map (ambientChartOver false)) := by
      rw [schemeComplexPoints.range_map_of_isOpenImmersion]
      exact h
    obtain ⟨x, rfl⟩ := he
    refine ⟨finiteAmbientInclusion (affineBaseModelAnalyticProduct x), ?_⟩
    change chartPoint false (affineBaseModelAnalyticProduct x) = _
    unfold chartPoint
    rw [Homeomorph.symm_apply_apply]
  · have he : p ∈ Set.range (schemeComplexPoints.map (ambientChartOver true)) := by
      rw [schemeComplexPoints.range_map_of_isOpenImmersion]
      exact h
    obtain ⟨x, rfl⟩ := he
    refine ⟨infinityAmbientInclusion (affineBaseModelAnalyticProduct x), ?_⟩
    change chartPoint true (affineBaseModelAnalyticProduct x) = _
    unfold chartPoint
    rw [Homeomorph.symm_apply_apply]

private theorem compactAmbientPoint_injective : Function.Injective compactAmbientPoint := by
  intro a b h
  induction a using Quotient.inductionOn with
  | h p =>
    induction b using Quotient.inductionOn with
    | h q => exact Quotient.sound ((rawCompactAmbientPoint_eq p q).mp h)

private theorem continuous_compactAmbientPoint : Continuous compactAmbientPoint := by
  apply (isQuotientMap_quotient_mk' (s := ambientPointSetoid)).continuous_iff.mpr
  exact Continuous.sumElim (chartPoint_open false).continuous (chartPoint_open true).continuous

private theorem isOpenMap_compactAmbientPoint : IsOpenMap compactAmbientPoint := by
  intro U hU
  have he : compactAmbientPoint '' U =
      chartPoint false '' (finiteAmbientInclusion ⁻¹' U) ∪
        chartPoint true '' (infinityAmbientInclusion ⁻¹' U) := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      induction a using Quotient.inductionOn with
      | h a =>
        cases a with
        | inl p => exact Or.inl ⟨p, ha, rfl⟩
        | inr p => exact Or.inr ⟨p, ha, rfl⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨finiteAmbientInclusion p, hp, rfl⟩
      · exact ⟨infinityAmbientInclusion p, hp, rfl⟩
  rw [he]
  exact ((chartPoint_open false).isOpenMap _ (hU.preimage continuous_finiteAmbientInclusion)).union
    ((chartPoint_open true).isOpenMap _ (hU.preimage continuous_infinityAmbientInclusion))

/-- The comparison from the analytic compact ambient space to the ordinary
complex points of the actual compact ambient scheme. -/
def compactAmbientPointHomeomorph : CompactAmbient ≃ₜ schemeComplexPoints compactAmbientSchemeOver :=
  (Equiv.ofBijective compactAmbientPoint
    ⟨compactAmbientPoint_injective, compactAmbientPoint_surjective⟩).toHomeomorphOfContinuousOpen
    continuous_compactAmbientPoint isOpenMap_compactAmbientPoint

theorem compactAmbientPointHomeomorph_finite (p : Ambient) :
    compactAmbientPointHomeomorph (finiteAmbientInclusion p) =
      schemeComplexPoints.map (ambientChartOver false) (affineBaseModelAnalyticProduct.symm p) := rfl

theorem compactAmbientPointHomeomorph_infinity (p : Ambient) :
    compactAmbientPointHomeomorph (infinityAmbientInclusion p) =
      schemeComplexPoints.map (ambientChartOver true) (affineBaseModelAnalyticProduct.symm p) := rfl

#print axioms compactAmbientPointHomeomorph

end

end MumfordUpstream.CubicAlgebraicAmbient
