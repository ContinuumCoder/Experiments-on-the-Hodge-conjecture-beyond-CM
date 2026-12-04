import MumfordUpstream.CubicAnalyticPoleAffineSheaf
import OAI.AlgebraicGeometry.SheafCohomology.Cech

/-! # Leray comparison for the actual analytic pole cover -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Set
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicRelativePurity
open MumfordUpstream.CubicAnalyticRelativeCharts MumfordUpstream.CubicAnalyticRelativeFrame
open OAI.AlgebraicGeometry.SheafCohomology
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveCoordinatesIn.Algebraic.ProjectiveCoordinates

noncomputable section

def ambientProjectiveCover (a : AmbientChartIndex) : Opens ambientTop :=
  projectiveAmbientOpen a.1 a.2

theorem ambientProjectiveCover_covers : iSup ambientProjectiveCover = ⊤ := by
  apply le_antisymm le_top
  intro z _
  obtain ⟨a, ha⟩ := ambientAnalyticCharts_cover z
  rw [ambientAnalyticChart_source] at ha
  obtain ⟨x, rfl⟩ := ha
  apply le_iSup ambientProjectiveCover a
  refine ⟨(normalizedToPatch a.2).symm (modelToPatch a.2 x), ?_⟩
  unfold normalizedAmbientChart ambientChartParametrization
  rw [ContinuousLinearEquiv.apply_symm_apply]

private def tupleFibreIndices {q : ℕ} (t : Fin (q + 1) → AmbientChartIndex) : Finset (Fin 5) :=
  Finset.univ.image (fun k => (t k).2)

private def tupleMeetsBothBaseCharts {q : ℕ} (t : Fin (q + 1) → AmbientChartIndex) : Bool :=
  decide (∃ k, (t k).1 ≠ (t 0).1)

private theorem tupleContainsReferencePivot {q : ℕ} (t : Fin (q + 1) → AmbientChartIndex) :
    (t 0).2 ∈ tupleFibreIndices t :=
  Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩

private theorem tupleMembership_at_reference {q : ℕ} (t : Fin (q + 1) → AmbientChartIndex) (x : Ambient) :
    (∀ k, chartInclusion (t 0).1 x ∈ ambientProjectiveCover (t k)) ↔
      (∀ p ∈ tupleFibreIndices t, InPatch p x.2) ∧
        (tupleMeetsBothBaseCharts t = true → x.1 ≠ 0) := by
  have hm (k : Fin (q + 1)) :
      chartInclusion (t 0).1 x ∈ ambientProjectiveCover (t k) ↔
        InPatch (t k).2 x.2 ∧ ((t k).1 ≠ (t 0).1 → x.1 ≠ 0) := by
    change (chartInclusion (t 0).1 x ∈ range (normalizedAmbientChart (t k).1 (t k).2)) ↔ _
    by_cases h : (t k).1 = (t 0).1
    · simpa [h] using chartInclusion_mem_normalizedAmbientChart (t 0).1 (t k).2 x
    · have e : (t k).1 = !(t 0).1 := by
        cases hk : (t k).1 <;> cases h₀ : (t 0).1 <;> simp_all
      rw [e, chartInclusion_mem_oppositeAmbientChart]
      cases (t 0).1 <;> simp [and_comm]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
      exact ((hm k).mp (h k)).1
    · intro hh
      obtain ⟨k, hk⟩ := of_decide_eq_true hh
      exact ((hm k).mp (h k)).2 hk
  · rintro ⟨h, h₀⟩ k
    apply (hm k).mpr
    refine ⟨h _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩), ?_⟩
    exact fun hk => h₀ (decide_eq_true ⟨k, hk⟩)

set_option maxHeartbeats 900000 in
theorem ambientProjectiveCover_tuple_intersection (q : ℕ) (t : Fin (q + 1) → AmbientChartIndex) :
    (∏ᶜ fun k => ambientProjectiveCover (t k)) =
      relativeAmbientIntersection (t 0).1 (tupleMeetsBothBaseCharts t) (tupleFibreIndices t) := by
  rw [Cech.Cochains.TopologicalSpace.Opens.piObj_eq_iInf]
  let V := relativeAmbientIntersection (t 0).1 (tupleMeetsBothBaseCharts t) (tupleFibreIndices t)
  ext z
  have hz : z ∈ (⨅ k, ambientProjectiveCover (t k)) ↔ ∀ k, z ∈ ambientProjectiveCover (t k) := by
    change z ∈ ((⨅ k, ambientProjectiveCover (t k) : Opens ambientTop) : Set ambientTop) ↔ _
    rw [Opens.coe_iInf, Set.mem_iInter]
    rfl
  change z ∈ (⨅ k, ambientProjectiveCover (t k) : Opens ambientTop) ↔ z ∈ V
  rw [hz]
  have hn (y : NormalizedIndex (some (t 0).2) → ℂ) :
      (∀ k, normalizedAmbientChart (t 0).1 (t 0).2 y ∈ ambientProjectiveCover (t k)) ↔
        normalizedAmbientChart (t 0).1 (t 0).2 y ∈ V := by
    let z' : Ambient := ((normalizedToPatch (t 0).2 y) (baseCoord (t 0).2),
      Projectivization.mk' ℂ (fibreNormalized (t 0).2 (normalizedToPatch (t 0).2 y)))
    change (∀ k, chartInclusion (t 0).1 z' ∈ ambientProjectiveCover (t k)) ↔ chartInclusion (t 0).1 z' ∈ V
    exact (tupleMembership_at_reference t z').trans
      (chartInclusion_mem_relativeAmbientIntersection (t 0).1 (tupleMeetsBothBaseCharts t) (tupleFibreIndices t) z').symm
  constructor
  · intro h
    obtain ⟨y, rfl⟩ := h 0
    exact (hn y).mp h
  · intro h
    obtain ⟨y, rfl⟩ := relativeAmbientIntersection_le_projectiveOpen (t 0).1 (tupleMeetsBothBaseCharts t)
      (t 0).2 (tupleFibreIndices t) (tupleContainsReferencePivot t) h
    exact (hn y).mpr h

theorem ambientPoleCechIntersectionsAcyclic (p k : ℕ) :
    Cech.VerticalComparison.TopCat.Sheaf.CechIntersectionsAcyclic ambientProjectiveCover
      (ambientPoleAdditiveSheaf p k) := by
  intro q t n
  change Subsingleton (Sheaf.H.{0} (restrictedAmbientPole p k (∏ᶜ fun j => ambientProjectiveCover (t j))) (n + 1))
  rw [ambientProjectiveCover_tuple_intersection]
  exact ambientPoleIntersection_acyclic (t 0).1 (tupleMeetsBothBaseCharts t) (t 0).2 (tupleFibreIndices t)
    (tupleContainsReferencePivot t) p k n

theorem ambientProjectiveCover_fixedBase_tuple (b : Bool) {q : ℕ} (t : Fin (q + 1) → Fin 5) :
    (∏ᶜ fun k => ambientProjectiveCover (b, t k)) =
      relativeAmbientIntersection b false (Finset.univ.image t) := by
  rw [ambientProjectiveCover_tuple_intersection q (fun k => (b, t k))]
  have h : tupleMeetsBothBaseCharts (fun k : Fin (q + 1) => (b, t k)) = false := by
    simp [tupleMeetsBothBaseCharts]
  rw [h]
  rfl

/-- The diagonal chart of the overlap of the two affine bases. -/
def diagonalProjectiveCover (p : Fin 5) : Opens ambientTop :=
  relativeAmbientIntersection false true {p}

theorem diagonalProjectiveCover_le (p : Fin 5) (b : Bool) :
    diagonalProjectiveCover p ≤ ambientProjectiveCover (b, p) := by
  cases b
  · exact relativeAmbientIntersection_le_projectiveOpen false true p {p} (Finset.mem_singleton_self p)
  · intro z hz
    obtain ⟨x, rfl⟩ := relativeAmbientIntersection_le_projectiveOpen false true p {p}
      (Finset.mem_singleton_self p) hz
    let y : Ambient := ((normalizedToPatch p x) (baseCoord p),
      Projectivization.mk' ℂ (fibreNormalized p (normalizedToPatch p x)))
    change chartInclusion false y ∈ range (normalizedAmbientChart true p)
    obtain ⟨h, h₀⟩ := (chartInclusion_mem_relativeAmbientIntersection false true {p} y).mp hz
    exact (chartInclusion_mem_oppositeAmbientChart false p y).mpr ⟨h₀ rfl, h p (by simp)⟩

theorem mixedCover_le_diagonal (p q : Fin 5) :
    ambientProjectiveCover (false, p) ⊓ ambientProjectiveCover (true, q) ≤
      diagonalProjectiveCover p ⊓ diagonalProjectiveCover q := by
  rintro z ⟨⟨x, rfl⟩, hq⟩
  let y : Ambient := ((normalizedToPatch p x) (baseCoord p),
    Projectivization.mk' ℂ (fibreNormalized p (normalizedToPatch p x)))
  obtain ⟨h₀, hq'⟩ := (chartInclusion_mem_oppositeAmbientChart false q y).mp hq
  have hp : InPatch p y.2 := (chartInclusion_mem_normalizedAmbientChart false p y).mp ⟨x, rfl⟩
  exact ⟨(chartInclusion_mem_relativeAmbientIntersection false true {p} y).mpr
    ⟨fun j hj => (Finset.mem_singleton.mp hj).symm ▸ hp, fun _ => h₀⟩,
    (chartInclusion_mem_relativeAmbientIntersection false true {q} y).mpr
      ⟨fun j hj => (Finset.mem_singleton.mp hj).symm ▸ hq', fun _ => h₀⟩⟩

theorem diagonalProjectiveCover_tuple (q : ℕ) (t : Fin (q + 1) → Fin 5) :
    (∏ᶜ fun k => diagonalProjectiveCover (t k)) =
      relativeAmbientIntersection false true (Finset.univ.image t) := by
  rw [Cech.Cochains.TopologicalSpace.Opens.piObj_eq_iInf]
  apply le_antisymm
  · intro z hz
    obtain ⟨x, rfl⟩ := diagonalProjectiveCover_le (t 0) false
      (iInf_le (fun k => diagonalProjectiveCover (t k)) 0 hz)
    let y : Ambient := ((normalizedToPatch (t 0) x) (baseCoord (t 0)),
      Projectivization.mk' ℂ (fibreNormalized (t 0) (normalizedToPatch (t 0) x)))
    apply (chartInclusion_mem_relativeAmbientIntersection false true (Finset.univ.image t) y).mpr
    have h (k : Fin (q + 1)) := (chartInclusion_mem_relativeAmbientIntersection false true {t k} y).mp
      (iInf_le (fun k => diagonalProjectiveCover (t k)) k hz)
    refine ⟨?_, (h 0).2⟩
    intro p hp
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
    exact (h k).1 _ (Finset.mem_singleton_self _)
  · apply le_iInf
    intro k
    exact relativeAmbientIntersection_antitone false true (Finset.singleton_subset_iff.mpr
      (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩))

/-- The genuine compact analytic pole-sheaf cohomology is computed by
the finite affine cover, with no auxiliary acyclicity hypothesis. -/
def ambientPoleCoverCechComparison (p k n : ℕ) :
    ((cechComplexFunctor ambientProjectiveCover).obj (ambientPoleAdditiveSheaf p k).obj).homology (n + 1) ≅
      (Sheaf.functorH.{0} (Opens.grothendieckTopology CompactAmbient) (n + 1)).obj (ambientPoleAdditiveSheaf p k) :=
  Cech.Comparison.TopCat.Sheaf.cechHomologySuccIsoOfAcyclicIntersections ambientProjectiveCover
    (ambientPoleAdditiveSheaf p k) ambientProjectiveCover_covers (ambientPoleCechIntersectionsAcyclic p k) n

#print axioms ambientPoleCoverCechComparison

end

end MumfordUpstream.CubicAmbientTopology
