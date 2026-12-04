import MumfordUpstream.CubicAnalyticCechRestrictions
import MumfordUpstream.CubicAnalyticPoleCechCover
import MumfordUpstream.CubicAnalyticRelativePoleCech

/-! # Restriction from a Čech cover to the relative projective charts -/

namespace MumfordUpstream.CubicAnalyticRelativePoleCover

open CategoryTheory Opposite CategoryTheory.Limits TopologicalSpace
open CubicAmbientTopology CubicAnalyticRelativeCharts CubicAnalyticRelativePoleFrames
open CubicAnalyticRelativePoleCech CubicAnalyticCechRestrictions
open OAI.AlgebraicGeometry.SheafCohomology
open OAI.AlgebraicGeometry.Comparison.Betti.SupportedCochains.Cech

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

abbrev rawSimplePolePresheaf : (Opens CompactAmbient)ᵒᵖ ⥤ AddCommGrpCat.{0} :=
  ambientPolePresheaf 4 1 ∅ ⋙ forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}

abbrev RawSections (V : Opens CompactAmbient) := Sections rawSimplePolePresheaf V

abbrev RawCochain {ι : Type} (U : ι → Opens CompactAmbient) (q : ℕ) := Cochain rawSimplePolePresheaf U q

theorem relativeIntersection_le_cover {ι : Type} (U : ι → Opens CompactAmbient) (b punctured : Bool)
    (φ : Fin 5 → ι) (h : ∀ j, relativeAmbientIntersection b punctured {j} ≤ U (φ j))
    {q : ℕ} (t : Fin (q + 1) → Fin 5) : relativeAmbientIntersection b punctured (pivotSet t) ≤
      TupleOpen U (φ ∘ t) := by
  apply le_tupleOpen
  intro j
  exact (relativeAmbientIntersection_antitone b punctured (Finset.singleton_subset_iff.mpr
    (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))).trans (h (t j))

def rawCochainToRelative {ι : Type} (U : ι → Opens CompactAmbient) (b punctured : Bool)
    (φ : Fin 5 → ι) (h : ∀ j, relativeAmbientIntersection b punctured {j} ≤ U (φ j))
    {q : ℕ} (z : RawCochain U q) : RelativePoleCochains b punctured q :=
  fun t => cochainOn rawSimplePolePresheaf U z (φ ∘ t)
    (relativeIntersection_le_cover U b punctured φ h t)

@[simp]
theorem rawCochainToRelative_zero {ι : Type} (U : ι → Opens CompactAmbient) (b punctured : Bool)
    (φ : Fin 5 → ι) (h : ∀ j, relativeAmbientIntersection b punctured {j} ≤ U (φ j)) (q : ℕ) :
    rawCochainToRelative U b punctured φ h (0 : RawCochain U q) = 0 := by
  funext t
  unfold rawCochainToRelative cochainOn
  rw [map_zero, Pi.zero_apply, map_zero]
  rfl

theorem rawCochainToRelative_d {ι : Type} (U : ι → Opens CompactAmbient) (b punctured : Bool)
    (φ : Fin 5 → ι) (h : ∀ j, relativeAmbientIntersection b punctured {j} ≤ U (φ j))
    {q : ℕ} (z : RawCochain U q) :
    rawCochainToRelative U b punctured φ h (((cechComplexFunctor U).obj rawSimplePolePresheaf).d q (q + 1) z) =
      relativePoleCechDifferential b punctured q (rawCochainToRelative U b punctured φ h z) := by
  funext t
  unfold rawCochainToRelative relativePoleCechDifferential
  refine (cochainOn_d rawSimplePolePresheaf U z (φ ∘ t)
    (relativeIntersection_le_cover U b punctured φ h t)).trans ?_
  apply Finset.sum_congr rfl
  intro k _
  let ht := supportCechDelete_range_subset t k
  let hV := relativeAmbientIntersection_antitone b punctured ht
  let hW := relativeIntersection_le_cover U b punctured φ h (supportCechDelete t k)
  let z' := Cech.Cochains.TopologicalSpace.cechCochainAddEquiv rawSimplePolePresheaf U q z (φ ∘ supportCechDelete t k)
  exact congrArg (fun v : RelativePoleSections b punctured (pivotSet t) => (-1 : ℤ) ^ k.val • v)
    (restrict_restrict rawSimplePolePresheaf hV hW z').symm

theorem fixedBaseCover_le (b : Bool) (j : Fin 5) :
    relativeAmbientIntersection b false {j} ≤ ambientProjectiveCover (b, j) :=
  relativeAmbientIntersection_le_projectiveOpen b false j {j} (Finset.mem_singleton_self j)

def onBaseChart (b : Bool) {q : ℕ} (z : RawCochain ambientProjectiveCover q) :
    RelativePoleCochains b false q :=
  rawCochainToRelative ambientProjectiveCover b false (Prod.mk b) (fixedBaseCover_le b) z

theorem onBaseChart_boundary (b : Bool) (z : RawCochain ambientProjectiveCover 1)
    (hz : ((cechComplexFunctor ambientProjectiveCover).obj rawSimplePolePresheaf).d 1 2 z = 0) :
    ∃ v : RelativePoleCochains b false 0, relativePoleCechDifferential b false 0 v = onBaseChart b z := by
  apply relativePoleCechOneCocycle_boundary
  change relativePoleCechDifferential b false 1
    (rawCochainToRelative ambientProjectiveCover b false (Prod.mk b) (fixedBaseCover_le b) z) = 0
  rw [← rawCochainToRelative_d, hz, rawCochainToRelative_zero]

end

end MumfordUpstream.CubicAnalyticRelativePoleCover
