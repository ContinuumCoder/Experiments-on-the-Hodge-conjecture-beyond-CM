import MumfordUpstream.CubicAnalyticRelativePoleFrames
import MumfordUpstream.CubicAnalyticRelativeEulerCech

/-! # Actual analytic simple-pole Čech primitives over the affine base charts -/

namespace MumfordUpstream.CubicAnalyticRelativePoleCech

open TopologicalSpace
open CubicAnalyticRelativePoleFrames CubicAnalyticRelativeCech CubicAnalyticRelativeEulerCech
open OAI.AlgebraicGeometry.Comparison.Betti.SupportedCochains.Cech

noncomputable section

set_option synthInstance.maxHeartbeats 160000

set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

abbrev pivotSet {q : ℕ} (t : Fin (q + 1) → Fin 5) := Finset.univ.image t

theorem tuple_pivot_mem {q : ℕ} (t : Fin (q + 1) → Fin 5) :
    t 0 ∈ pivotSet t := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩

abbrev RelativePoleCochains (b punctured : Bool) (q : ℕ) :=
  ∀ t : Fin (q + 1) → Fin 5, RelativePoleSections b punctured (pivotSet t)

abbrev RelativeCoefficientCochains (punctured : Bool) (q : ℕ) :=
  ∀ t : Fin (q + 1) → Fin 5, RelativePoleCoefficients punctured (pivotSet t)

def relativePoleCechDifferential (b punctured : Bool) (q : ℕ) (z : RelativePoleCochains b punctured q) :
    RelativePoleCochains b punctured (q + 1) :=
  fun t => ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
    relativePoleRestrict b punctured (supportCechDelete_range_subset t k) (z (supportCechDelete t k))

def relativeCoefficientCechDifferential (punctured : Bool) (q : ℕ) (c : RelativeCoefficientCochains punctured q) :
    RelativeCoefficientCochains punctured (q + 1) :=
  fun t => ∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
    relativeCoefficientRestrict punctured (supportCechDelete_range_subset t k) (c (supportCechDelete t k))

def relativeCochainToCoefficients (b punctured : Bool) (q : ℕ) (z : RelativePoleCochains b punctured q) :
    RelativeCoefficientCochains punctured q :=
  fun t => relativePoleToCoefficients b punctured (t 0) (pivotSet t) (tuple_pivot_mem t) (z t)

def relativeCochainFromCoefficients (b punctured : Bool) (q : ℕ) (c : RelativeCoefficientCochains punctured q) :
    RelativePoleCochains b punctured q :=
  fun t => relativePoleFromCoefficients b punctured (t 0) (pivotSet t) (tuple_pivot_mem t) (c t)

private theorem relativeCochain_roundtrip (b punctured : Bool) (q : ℕ)
    (z : RelativePoleCochains b punctured q) :
    relativeCochainFromCoefficients b punctured q (relativeCochainToCoefficients b punctured q z) = z :=
  funext (fun t => relativePole_roundtrip b punctured (t 0) (pivotSet t) (tuple_pivot_mem t) (z t))

set_option maxHeartbeats 1300000 in
private theorem relativeCochainFromCoefficients_differential (b punctured : Bool) (q : ℕ)
    (c : RelativeCoefficientCochains punctured q) :
    relativePoleCechDifferential b punctured q (relativeCochainFromCoefficients b punctured q c) =
      relativeCochainFromCoefficients b punctured (q + 1) (relativeCoefficientCechDifferential punctured q c) := by
  funext t
  let f := relativePoleFromCoefficients b punctured (t 0) (pivotSet t) (tuple_pivot_mem t)
  change (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
    relativePoleRestrict b punctured (supportCechDelete_range_subset t k)
      (relativeCochainFromCoefficients b punctured q c (supportCechDelete t k))) =
    f (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
      relativeCoefficientRestrict punctured (supportCechDelete_range_subset t k) (c (supportCechDelete t k)))
  rw [map_sum f]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_zsmul f]
  exact congrArg (fun z : RelativePoleSections b punctured (pivotSet t) => (-1 : ℤ) ^ k.val • z)
    (relativePoleFromCoefficients_restrict b punctured (supportCechDelete_range_subset t k)
      ((supportCechDelete t k) 0) (t 0) (tuple_pivot_mem (supportCechDelete t k)) (tuple_pivot_mem t)
      (c (supportCechDelete t k)))

set_option maxHeartbeats 900000 in
private theorem relativeCoefficientCechDifferential_base (punctured : Bool) (q : ℕ)
    (c : RelativeCoefficientCochains punctured q) (t : Fin (q + 2) → Fin 5) :
    (relativeCoefficientCechDifferential punctured q c t).1 =
      relativeCechDifferential punctured (-2) q (fun u => (c u).1) t := by
  let pr : RelativePoleCoefficients punctured (pivotSet t) →+
      CubicAnalyticRelativeEuler.FibreSections punctured (pivotSet t) (-2) := AddMonoidHom.fst _ _
  change pr (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
    relativeCoefficientRestrict punctured (supportCechDelete_range_subset t k) (c (supportCechDelete t k))) = _
  rw [map_sum pr]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_zsmul pr]
  rfl

set_option maxHeartbeats 900000 in
private theorem relativeCoefficientCechDifferential_fibre (punctured : Bool) (q : ℕ)
    (c : RelativeCoefficientCochains punctured q) (t : Fin (q + 2) → Fin 5) (j : Fin 5) :
    (relativeCoefficientCechDifferential punctured q c t).2 j =
      relativeCechDifferential punctured (-1) q (fun u => (c u).2 j) t := by
  let pr : RelativePoleCoefficients punctured (pivotSet t) →+
      CubicAnalyticRelativeEuler.FibreSections punctured (pivotSet t) (-1) :=
    { toFun := fun a => a.2 j, map_zero' := rfl, map_add' _ _ := rfl }
  change pr (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
    relativeCoefficientRestrict punctured (supportCechDelete_range_subset t k) (c (supportCechDelete t k))) = _
  rw [map_sum pr]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_zsmul pr]
  rfl

private theorem relativeCoefficientCycle (b punctured : Bool) (q : ℕ)
    (z : RelativePoleCochains b punctured q) (hz : relativePoleCechDifferential b punctured q z = 0) :
    let c := relativeCochainToCoefficients b punctured q z
    ∀ t : Fin (q + 2) → Fin 5, (relativeCoefficientCechDifferential punctured q c t).1 = 0 ∧
      ∃ r, (relativeCoefficientCechDifferential punctured q c t).2 = radialInclusion punctured (pivotSet t) r := by
  let c := relativeCochainToCoefficients b punctured q z
  have h := relativeCochainFromCoefficients_differential b punctured q c
  rw [show relativeCochainFromCoefficients b punctured q c = z from relativeCochain_roundtrip b punctured q z, hz] at h
  change ∀ t : Fin (q + 2) → Fin 5, (relativeCoefficientCechDifferential punctured q c t).1 = 0 ∧
    ∃ r, (relativeCoefficientCechDifferential punctured q c t).2 = radialInclusion punctured (pivotSet t) r
  intro t
  let f := relativePoleFromCoefficients b punctured (t 0) (pivotSet t) (tuple_pivot_mem t)
  have ht : f (relativeCoefficientCechDifferential punctured q c t) = f 0 :=
    (congrFun h.symm t).trans f.map_zero.symm
  obtain ⟨hbase, r, hr⟩ := (relativePoleFromCoefficients_eq_iff b punctured (t 0) (pivotSet t)
    (tuple_pivot_mem t) (relativeCoefficientCechDifferential punctured q c t) 0).mp ht
  refine ⟨hbase, r, ?_⟩
  exact (sub_zero _).symm.trans hr

set_option maxHeartbeats 2300000 in
/-- Every analytic Čech one-cocycle of actual simple-pole sections on
the relative projective cover is a boundary, for either kind of base chart. -/
theorem relativePoleCechOneCocycle_boundary (b punctured : Bool) (z : RelativePoleCochains b punctured 1)
    (hz : relativePoleCechDifferential b punctured 1 z = 0) :
    ∃ v : RelativePoleCochains b punctured 0, relativePoleCechDifferential b punctured 0 v = z := by
  let c := relativeCochainToCoefficients b punctured 1 z
  let D := relativeCoefficientCechDifferential punctured 1 c
  have hzC (t : Fin 3 → Fin 5) : (D t).1 = 0 ∧ ∃ r, (D t).2 = radialInclusion punctured (pivotSet t) r :=
    relativeCoefficientCycle b punctured 1 z hz t
  let e : relativeCochains (I := Fin 5) punctured (-2) 2 := fun t => ((hzC t).2).choose
  have he : ∀ j, relativeCechDifferential punctured (-1) 1 (fun t => (c t).2 j) =
      negativeEulerComponent punctured 2 j e := by
    intro j
    funext t
    exact (relativeCoefficientCechDifferential_fibre punctured 1 c t j).symm.trans
      (congrFun ((hzC t).2).choose_spec j)
  have hbase (t : Fin 3 → Fin 5) : relativeCechDifferential punctured (-2) 1 (fun u => (c u).1) t = 0 :=
    (relativeCoefficientCechDifferential_base punctured 1 c t).symm.trans (hzC t).1
  obtain ⟨x, hx⟩ := positiveRelativeCechCocycle_boundary punctured (-2) 0 (by decide)
    (fun t => (c t).1) hbase
  obtain ⟨r, w, hw⟩ := positiveEulerQuotientCocycle_boundary (I := Fin 5) punctured 0 (by decide) (by decide)
    (fun j t => (c t).2 j) e he
  let a : RelativeCoefficientCochains punctured 0 := fun t => (x t, fun j => w j t)
  refine ⟨relativeCochainFromCoefficients b punctured 0 a, ?_⟩
  rw [relativeCochainFromCoefficients_differential]
  funext t
  let d := relativeCoefficientCechDifferential punctured 0 a t
  have hd₁ : d.1 = (c t).1 := (relativeCoefficientCechDifferential_base punctured 0 a t).trans (congrFun hx t)
  have hd₂ : (c t).2 - d.2 = radialInclusion punctured (pivotSet t) (r t) := by
    funext j
    have h := (relativeCoefficientCechDifferential_fibre punctured 0 a t j).trans (congrFun (hw j) t)
    change d.2 j = (c t).2 j - (radialInclusion punctured (pivotSet t) (r t)) j at h
    change (c t).2 j - d.2 j = _
    rw [h]
    apply Subtype.ext
    apply Subtype.ext
    funext x
    exact sub_sub_cancel _ _
  exact (relativePoleFromCoefficients_eq_of_radial b punctured (t 0) (pivotSet t) (tuple_pivot_mem t)
    (c t) d hd₁.symm ⟨_, hd₂⟩).symm.trans
    (relativePole_roundtrip b punctured (t 0) (pivotSet t) (tuple_pivot_mem t) (z t))

set_option maxHeartbeats 1650000 in
/-- A matching family of actual relative simple-pole sections is zero on
a full affine base or the punctured overlap. -/
theorem relativePoleCechZeroCocycle_zero (b punctured : Bool) (z : RelativePoleCochains b punctured 0)
    (hz : relativePoleCechDifferential b punctured 0 z = 0) : z = 0 := by
  let c := relativeCochainToCoefficients b punctured 0 z
  let D := relativeCoefficientCechDifferential punctured 0 c
  have hzC (t : Fin 2 → Fin 5) : (D t).1 = 0 ∧ ∃ r, (D t).2 = radialInclusion punctured (pivotSet t) r :=
    relativeCoefficientCycle b punctured 0 z hz t
  let e : relativeCochains (I := Fin 5) punctured (-2) 1 := fun t => ((hzC t).2).choose
  have he : ∀ j, relativeCechDifferential punctured (-1) 0 (fun t => (c t).2 j) =
      negativeEulerComponent punctured 1 j e := by
    intro j
    funext t
    exact (relativeCoefficientCechDifferential_fibre punctured 0 c t j).symm.trans
      (congrFun ((hzC t).2).choose_spec j)
  have hbase (t : Fin 2 → Fin 5) : relativeCechDifferential punctured (-2) 0 (fun u => (c u).1) t = 0 :=
    (relativeCoefficientCechDifferential_base punctured 0 c t).symm.trans (hzC t).1
  have hx := negativeRelativeCechZeroCocycle_zero punctured (by decide) (fun t => (c t).1) hbase
  obtain ⟨r, hr⟩ := zeroEulerQuotientCocycle_radial (I := Fin 5) punctured (by decide) (fun j t => (c t).2 j) e he
  funext t
  let f := relativePoleFromCoefficients b punctured (t 0) (pivotSet t) (tuple_pivot_mem t)
  have hr' : (c t).2 = radialInclusion punctured (pivotSet t) (r t) := by
    funext j
    exact congrFun (hr j) t
  have hc : f (c t) = f 0 := relativePoleFromCoefficients_eq_of_radial b punctured (t 0) (pivotSet t)
    (tuple_pivot_mem t) (c t) 0 (hx t) ⟨r t, (sub_zero _).trans hr'⟩
  exact (relativePole_roundtrip b punctured (t 0) (pivotSet t) (tuple_pivot_mem t) (z t)).symm.trans (hc.trans f.map_zero)

#print axioms relativePoleCechOneCocycle_boundary
#print axioms relativePoleCechZeroCocycle_zero

end

end MumfordUpstream.CubicAnalyticRelativePoleCech
