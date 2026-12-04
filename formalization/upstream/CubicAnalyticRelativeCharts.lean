import MumfordUpstream.CubicAnalyticRelativeCech
import MumfordUpstream.CubicAnalyticRelativeFrame
import MumfordUpstream.CubicAmbientAnalyticAtlas

/-! # Normalized coordinate domains of the cubic ambient chart cover -/

namespace MumfordUpstream.CubicAnalyticRelativeCharts

open Set TopologicalSpace Topology
open Mumford.Cubic
open CubicAmbientTopology CubicProjectiveTopology CubicRelativePurity
open CubicAnalyticRelativeCech CubicAnalyticRelativeFrame
open OAI.AlgebraicGeometry.ComplexPoints.Analytic
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveCoordinatesIn.Algebraic.ProjectiveCoordinates
open OAI.AlgebraicGeometry.Comparison.Betti.Laurent.SectorTo.Dolbeault

noncomputable section

private def coneIndex : Option (Fin 5) ≃ Fin 6 where
  toFun x := x.elim 0 Fin.succ
  invFun x := Fin.cases none some x
  left_inv x := by cases x <;> rfl
  right_inv x := Fin.cases rfl (fun _ => rfl) x

private def patchIndex (p : Fin 5) : NormalizedIndex (some p) ≃ ProjectivePatchIndex p :=
  coneIndex.subtypeEquiv fun _ =>
    ⟨fun hn h => hn (coneIndex.injective h), fun hn h => hn (congrArg coneIndex h)⟩

/-- Reindexing the normalized cone coordinates by the manuscript's affine
chart indices, with the base coordinate in position zero. -/
def normalizedToPatch (p : Fin 5) :
    (NormalizedIndex (some p) → ℂ) ≃L[ℂ] (ProjectivePatchIndex p → ℂ) :=
  (LinearEquiv.piCongrLeft ℂ (fun _ : ProjectivePatchIndex p => ℂ) (patchIndex p)).toContinuousLinearEquiv

theorem normalizedToPatch_base (p : Fin 5) (y : NormalizedIndex (some p) → ℂ) :
    normalizedToPatch p y (baseCoord p) = y ⟨none, by simp⟩ := rfl

theorem normalizedToPatch_coordinate (p q : Fin 5) (hq : q ≠ p)
    (y : NormalizedIndex (some p) → ℂ) :
    normalizedToPatch p y ⟨q.succ, fun e => hq (Fin.succ_injective _ e)⟩ =
      y ⟨some q, fun e => hq (Option.some.inj e)⟩ := rfl

private theorem normalizedToPatch_fibre (p : Fin 5) (y : NormalizedIndex (some p) → ℂ) (q : Fin 5) :
    (fibreNormalized p (normalizedToPatch p y)).val q = insertUnit (some p) y (some q) := by
  by_cases h : q = p
  · subst q
    simp [fibreNormalized, dehomogenizedLift, insertUnit]
  · have hf : (q.succ : Fin 6) ≠ p.succ := fun e => h (Fin.succ_injective _ e)
    have ho : some q ≠ some p := fun e => h (Option.some.inj e)
    simp only [fibreNormalized, dehomogenizedLift, hf, insertUnit, ho, dite_false]
    rfl

/-- The genuine analytic affine fibre chart, in normal coordinates. -/
def normalizedAmbientChart (b : Bool) (p : Fin 5) (y : NormalizedIndex (some p) → ℂ) : CompactAmbient :=
  projectivePatchMap b p (normalizedToPatch p y)

theorem normalizedAmbientChart_isOpenEmbedding (b : Bool) (p : Fin 5) :
    IsOpenEmbedding (normalizedAmbientChart b p) :=
  (projectivePatchMap_isOpenEmbedding b p).comp (normalizedToPatch p).toHomeomorph.isOpenEmbedding

private theorem normalizedAmbientChart_eq (b : Bool) (p : Fin 5) (y : NormalizedIndex (some p) → ℂ) :
    normalizedAmbientChart b p y =
      chartInclusion b (y ⟨none, by simp⟩, ((ProjectiveCharts.projectiveAffineChart p).symm
        (fun j => y ⟨some j.val, fun e => j.property (Option.some.inj e)⟩)).val) := by
  unfold normalizedAmbientChart projectivePatchMap
  apply congrArg (chartInclusion b)
  refine Prod.ext (normalizedToPatch_base p y) ?_
  apply congrArg (Projectivization.mk' ℂ)
  apply Subtype.ext
  funext q
  rw [normalizedToPatch_fibre]
  by_cases h : q = p <;> simp [insertUnit, dropNormalizedCoordinate, h]

/-- The chart image is the nonvanishing locus of its pivot, inside the
selected affine base. -/
theorem chartInclusion_mem_normalizedAmbientChart (b : Bool) (p : Fin 5) (z : Ambient) :
    chartInclusion b z ∈ range (normalizedAmbientChart b p) ↔ InPatch p z.2 := by
  constructor
  · rintro ⟨y, hy⟩
    rw [normalizedAmbientChart_eq] at hy
    have h := congrArg Prod.snd ((chartInclusion_isOpenEmbedding b).injective hy)
    exact h ▸ ((ProjectiveCharts.projectiveAffineChart p).symm _).property
  · intro hp
    let v := ProjectiveCharts.projectiveAffineChart p ⟨z.2, hp⟩
    let y : NormalizedIndex (some p) → ℂ := fun j =>
      (Option.rec (motive := fun a => a ≠ some p → ℂ) (fun _ => z.1)
        (fun q h => v ⟨q, fun hq => h (congrArg some hq)⟩) j.val) j.property
    refine ⟨y, ?_⟩
    rw [normalizedAmbientChart_eq]
    exact congrArg (chartInclusion b) (Prod.ext rfl
      (congrArg Subtype.val ((ProjectiveCharts.projectiveAffineChart p).symm_apply_apply ⟨z.2, hp⟩)))

private theorem overlapTransition_preserves_pivot (p : Fin 5) (z : OverlapAmbient) :
    InPatch p (overlapTransition z).2 ↔ InPatch p z.2 := by
  obtain ⟨h, z⟩ := z
  induction z using Projectivization.ind with
  | h v hv =>
    rw [show overlapTransition (h, Projectivization.mk ℂ v hv) =
      (⟨h.val⁻¹, inv_ne_zero h.property⟩, Projectivization.mk ℂ (fibreChange h.val v)
        (fibreChange_ne_zero h ⟨v, hv⟩)) from overlapTransition_mk h ⟨v, hv⟩]
    simp only [inPatch_mk_iff]
    fin_cases p <;> simp [fibreChange, h.property, div_eq_mul_inv]

private theorem opposite_chartInclusion (b : Bool) (r : OverlapAmbient) :
    chartInclusion (!b) ((overlapTransition r).1.val, (overlapTransition r).2) =
      chartInclusion b (r.1.val, r.2) := by
  cases b
  · exact (ambientOverlapChart_infinity r).symm.trans (ambientOverlapChart_finite r)
  · have h := (ambientOverlapChart_finite (overlapTransition r)).symm.trans
      (ambientOverlapChart_infinity (overlapTransition r))
    rw [overlapTransition_involutive r] at h
    exact h

/-- The diagonal transition between the two base charts preserves the
nonvanishing condition for each projective coordinate. -/
theorem chartInclusion_mem_oppositeAmbientChart (b : Bool) (p : Fin 5) (z : Ambient) :
    chartInclusion b z ∈ range (normalizedAmbientChart (!b) p) ↔ z.1 ≠ 0 ∧ InPatch p z.2 := by
  constructor
  · rintro ⟨y, hy⟩
    let z' : Ambient := ((normalizedToPatch p y) (baseCoord p),
      Projectivization.mk' ℂ (fibreNormalized p (normalizedToPatch p y)))
    have hh : chartInclusion (!b) z' = chartInclusion b z := hy
    have h₀ : z.1 ≠ 0 := by
      cases b
      · obtain ⟨r, hr, _⟩ := ambientOverlap_of_eq hh.symm
        exact (congrArg Prod.fst hr) ▸ r.1.property
      · obtain ⟨r, _, hr⟩ := ambientOverlap_of_eq hh
        exact (congrArg Prod.fst hr) ▸ (overlapTransition r).1.property
    let r : OverlapAmbient := (⟨z.1, h₀⟩, z.2)
    have hp' : chartInclusion (!b) ((overlapTransition r).1.val, (overlapTransition r).2) ∈
        range (normalizedAmbientChart (!b) p) := ⟨y, hy.trans (opposite_chartInclusion b r).symm⟩
    exact ⟨h₀, (overlapTransition_preserves_pivot p r).mp
      ((chartInclusion_mem_normalizedAmbientChart (!b) p _).mp hp')⟩
  · rintro ⟨h₀, hp⟩
    let r : OverlapAmbient := (⟨z.1, h₀⟩, z.2)
    have h := (chartInclusion_mem_normalizedAmbientChart (!b) p
      ((overlapTransition r).1.val, (overlapTransition r).2)).mpr
      ((overlapTransition_preserves_pivot p r).mpr hp)
    exact opposite_chartInclusion b r ▸ h

theorem chartInclusion_mem_other_base (b : Bool) (r : Ambient) :
    chartInclusion b r ∈ (if b then finiteAmbientOpen else infinityAmbientOpen) ↔ r.1 ≠ 0 := by
  cases b
  · change finiteAmbientInclusion r ∈ range infinityAmbientInclusion ↔ r.1 ≠ 0
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨w, hw, _⟩ := ambientOverlap_of_eq hq.symm
      exact (congrArg Prod.fst hw) ▸ w.1.property
    · intro hz
      let w : OverlapAmbient := (⟨r.1, hz⟩, r.2)
      exact ⟨_, (ambientOverlapChart_infinity w).symm.trans (ambientOverlapChart_finite w)⟩
  · change infinityAmbientInclusion r ∈ range finiteAmbientInclusion ↔ r.1 ≠ 0
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨w, _, hw⟩ := ambientOverlap_of_eq hq
      exact (congrArg Prod.fst hw) ▸ (overlapTransition w).1.property
    · intro hz
      let w : OverlapAmbient := (⟨r.1, hz⟩, r.2)
      let v := overlapTransition w
      have hv := ambientOverlapChart_infinity v
      rw [overlapTransition_involutive w] at hv
      exact ⟨_, (ambientOverlapChart_finite v).symm.trans hv⟩

/-- Membership in a simultaneous intersection of relative fibre charts
is exactly Laurent-coordinate nonvanishing in a normalized chart. -/
theorem normalizedAmbientChart_intersection (b punctured : Bool) (p : Fin 5) (s : Finset (Fin 5))
    (y : NormalizedIndex (some p) → ℂ) :
    y ∈ normalizedDomain (punctures punctured s) (some p) ↔
      (∀ q ∈ s, normalizedAmbientChart b p y ∈ range (normalizedAmbientChart b q)) ∧
      (punctured = true → normalizedAmbientChart b p y ∈ (if b then finiteAmbientOpen else infinityAmbientOpen)) := by
  let r : Ambient := (y ⟨none, by simp⟩, Projectivization.mk' ℂ (fibreNormalized p (normalizedToPatch p y)))
  have hr : normalizedAmbientChart b p y = chartInclusion b r := by
    unfold normalizedAmbientChart projectivePatchMap
    exact congrArg (chartInclusion b) (Prod.ext (normalizedToPatch_base p y) rfl)
  have hq (q : Fin 5) : normalizedAmbientChart b p y ∈ range (normalizedAmbientChart b q) ↔
      insertUnit (some p) y (some q) ≠ 0 := by
    rw [hr, chartInclusion_mem_normalizedAmbientChart]
    change InPatch q (Projectivization.mk ℂ _ (fibreNormalized p (normalizedToPatch p y)).property) ↔ _
    rw [inPatch_mk_iff, normalizedToPatch_fibre]
  have hb : normalizedAmbientChart b p y ∈ (if b then finiteAmbientOpen else infinityAmbientOpen) ↔
      y ⟨none, by simp⟩ ≠ 0 := by
    rw [hr]
    exact chartInclusion_mem_other_base b r
  have hs (q : Fin 5) : some q ∈ punctures punctured s ↔ q ∈ s := by
    cases punctured <;> simp [punctures]
  have hn : (none : Option (Fin 5)) ∈ punctures punctured s ↔ punctured = true := by
    cases punctured <;> simp [punctures]
  rw [mem_laurentCoordinateDomain]
  constructor
  · intro h
    constructor
    · intro q hqs
      apply (hq q).mpr
      by_cases e : some q = some p
      · simp [insertUnit, e]
      · have hm : (⟨some q, e⟩ : NormalizedIndex (some p)) ∈ normalizedPunctures (punctures punctured s) (some p) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hs q).mpr hqs⟩
        simpa only [insertUnit, dite_eq_right e] using h _ hm
    · intro hbase
      apply hb.mpr
      exact h _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn.mpr hbase⟩)
  · rintro ⟨h, hbase⟩ ⟨j, hj⟩ hm
    have hjm := (Finset.mem_filter.mp hm).2
    cases j with
    | none => exact hb.mp (hbase (hn.mp hjm))
    | some q =>
      simpa only [insertUnit, dite_eq_right hj] using (hq q).mp (h q ((hs q).mp hjm))

/-- The open set of a single projective affine chart of the analytic ambient space. -/
def projectiveAmbientOpen (b : Bool) (p : Fin 5) : Opens CompactAmbient :=
  ⟨range (normalizedAmbientChart b p), (normalizedAmbientChart_isOpenEmbedding b p).isOpen_range⟩

def ambientBaseOpen (b : Bool) : Opens CompactAmbient :=
  if b then infinityAmbientOpen else finiteAmbientOpen

/-- A nonempty finite projective chart intersection, over either the full
base chart or the overlap of the two base charts. -/
def relativeAmbientIntersection (b punctured : Bool) (s : Finset (Fin 5)) : Opens CompactAmbient :=
  (⨅ p : s, projectiveAmbientOpen b p.val) ⊓ (if punctured then ambientBaseOpen (!b) else ⊤)

theorem relativeAmbientIntersection_antitone (b punctured : Bool) {s t : Finset (Fin 5)} (h : s ⊆ t) :
    relativeAmbientIntersection b punctured t ≤ relativeAmbientIntersection b punctured s :=
  inf_le_inf (le_iInf fun q => iInf_le _ (⟨q.val, h q.property⟩ : t)) le_rfl

theorem chartInclusion_mem_relativeAmbientIntersection (b punctured : Bool) (s : Finset (Fin 5))
    (r : Ambient) :
    chartInclusion b r ∈ relativeAmbientIntersection b punctured s ↔
      (∀ p ∈ s, InPatch p r.2) ∧ (punctured = true → r.1 ≠ 0) := by
  have h : chartInclusion b r ∈ (⨅ p : s, projectiveAmbientOpen b p.val) ↔
      ∀ p ∈ s, InPatch p r.2 := by
    change chartInclusion b r ∈ ((⨅ p : s, projectiveAmbientOpen b p.val : Opens CompactAmbient) : Set _) ↔ _
    rw [Opens.coe_iInf]
    simp only [mem_iInter]
    constructor
    · intro ps p hp
      exact (chartInclusion_mem_normalizedAmbientChart b p r).mp (ps ⟨p, hp⟩)
    · rintro ps ⟨p, hp⟩
      exact (chartInclusion_mem_normalizedAmbientChart b p r).mpr (ps p hp)
  rw [relativeAmbientIntersection, Opens.mem_inf, h]
  cases punctured
  · simp
  · have hb : chartInclusion b r ∈ ambientBaseOpen (!b) ↔ r.1 ≠ 0 := by
      cases b with
      | false => exact chartInclusion_mem_other_base false r
      | true => exact chartInclusion_mem_other_base true r
    simp only [ite_true, true_implies]
    rw [hb]

theorem relativeAmbientIntersection_le_projectiveOpen (b punctured : Bool)
    (p : Fin 5) (s : Finset (Fin 5)) (hp : p ∈ s) :
    relativeAmbientIntersection b punctured s ≤ projectiveAmbientOpen b p :=
  inf_le_left.trans (iInf_le _ (⟨p, hp⟩ : s))

theorem relativeAmbientIntersection_subset_chart (b punctured : Bool)
    (p : Fin 5) (s : Finset (Fin 5)) (hp : p ∈ s) :
    (relativeAmbientIntersection b punctured s : Set CompactAmbient) ⊆ (ambientAnalyticChart (b, p)).source := by
  rw [ambientAnalyticChart_source]
  intro z hz
  obtain ⟨y, rfl⟩ := relativeAmbientIntersection_le_projectiveOpen b punctured p s hp hz
  refine ⟨(modelToPatch p).symm (normalizedToPatch p y), ?_⟩
  simp [normalizedAmbientChart, ambientChartParametrization]

theorem normalizedAmbientChart_image_intersection (b punctured : Bool)
    (p : Fin 5) (s : Finset (Fin 5)) (hp : p ∈ s) :
    normalizedAmbientChart b p '' (normalizedDomain (punctures punctured s) (some p) : Set _) =
      (relativeAmbientIntersection b punctured s : Set _) := by
  ext z
  have hz :
      z ∈ relativeAmbientIntersection b punctured s ↔
        (∀ q ∈ s, z ∈ range (normalizedAmbientChart b q)) ∧
          (punctured = true → z ∈ (if b then finiteAmbientOpen else infinityAmbientOpen)) := by
    change z ∈ (⨅ q : s, projectiveAmbientOpen b q.val) ⊓ (if punctured then ambientBaseOpen (!b) else ⊤) ↔ _
    have hleft : z ∈ (⨅ q : s, projectiveAmbientOpen b q.val) ↔
        ∀ q ∈ s, z ∈ range (normalizedAmbientChart b q) := by
      change z ∈ ((⨅ q : s, projectiveAmbientOpen b q.val : Opens CompactAmbient) : Set CompactAmbient) ↔ _
      simp [Opens.coe_iInf, projectiveAmbientOpen]
    cases b <;> cases punctured <;> simp [hleft, ambientBaseOpen]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hz.mpr ((normalizedAmbientChart_intersection b punctured p s x).mp hx)
  · intro h
    obtain ⟨x, rfl⟩ := (hz.mp h).1 p hp
    exact ⟨x, (normalizedAmbientChart_intersection b punctured p s x).mpr (hz.mp h), rfl⟩

/-- Actual finite ambient chart intersections are homeomorphic to products
of ordinary and punctured complex lines in normalized coordinates. -/
def relativeAmbientIntersectionHomeomorph (b punctured : Bool)
    (p : Fin 5) (s : Finset (Fin 5)) (hp : p ∈ s) :
    normalizedDomain (punctures punctured s) (some p) ≃ₜ relativeAmbientIntersection b punctured s :=
  (((normalizedAmbientChart_isOpenEmbedding b p).isEmbedding.comp
    (normalizedDomain (punctures punctured s) (some p)).isOpen.isOpenEmbedding_subtypeVal.isEmbedding).toHomeomorph).trans
      (Homeomorph.setCongr (by
        rw [← normalizedAmbientChart_image_intersection b punctured p s hp]
        ext z
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨x.val, x.property, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨⟨x, hx⟩, rfl⟩))

#print axioms normalizedAmbientChart_isOpenEmbedding
#print axioms normalizedAmbientChart_intersection
#print axioms relativeAmbientIntersectionHomeomorph

end

end MumfordUpstream.CubicAnalyticRelativeCharts
