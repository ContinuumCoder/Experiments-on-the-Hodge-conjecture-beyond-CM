import MumfordUpstream.CubicAnalyticRelativePoleCover
import OAI.AlgebraicGeometry.Comparison.Betti.ProjectiveTwist.CechVanishing

/-! # Vanishing of the first cohomology of the analytic simple-pole term -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Opposite CategoryTheory.Limits TopologicalSpace
open CubicAnalyticCechRestrictions CubicAnalyticRelativePoleCover
open CubicAnalyticRelativeCharts CubicAnalyticRelativePoleFrames CubicAnalyticRelativePoleCech
open OAI.AlgebraicGeometry.SheafCohomology
open OAI.AlgebraicGeometry.Comparison.Betti.SupportedCochains.Cech
open OAI.AlgebraicGeometry.Comparison.Betti.ProjectiveTwist.CechVanishing

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private abbrev P := rawSimplePolePresheaf
private abbrev U := ambientProjectiveCover
private abbrev K := (cechComplexFunctor U).obj P

private theorem relativeTuple_le_diagonal {q : ℕ} (t : Fin (q + 1) → Fin 5)
    (k : Fin (q + 1)) (b : Bool) : relativeAmbientIntersection false true (pivotSet t) ≤ U (b, t k) :=
  (relativeAmbientIntersection_antitone false true (Finset.singleton_subset_iff.mpr
    (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩))).trans (diagonalProjectiveCover_le (t k) b)

private def diagonalFamily (z : RawCochain U 1) : RelativePoleCochains false true 0 :=
  fun t => pairOn P U z (relativeTuple_le_diagonal t 0 false) (relativeTuple_le_diagonal t 0 true)

private theorem diagonalFamily_restrict (z : RawCochain U 1) (t : Fin 1 → Fin 5)
    {s : Finset (Fin 5)} (h : pivotSet t ⊆ s) :
    relativePoleRestrict false true h (diagonalFamily z t) =
      pairOn P U z ((relativeAmbientIntersection_antitone false true h).trans (relativeTuple_le_diagonal t 0 false))
        ((relativeAmbientIntersection_antitone false true h).trans (relativeTuple_le_diagonal t 0 true)) :=
  restrict_pairOn P U z (relativeAmbientIntersection_antitone false true h)
    (relativeTuple_le_diagonal t 0 false) (relativeTuple_le_diagonal t 0 true)

private abbrev ZeroOnSameBase (z : RawCochain U 1) := ∀ (b : Bool) (p q : Fin 5)
    {V : Opens CompactAmbient} (hp : V ≤ U (b, p)) (hq : V ≤ U (b, q)), pairOn P U z hp hq = 0

private theorem diagonalFamily_zero (z : RawCochain U 1) (hz : K.d 1 2 z = 0)
    (hs : ZeroOnSameBase z) : diagonalFamily z = 0 := by
  apply relativePoleCechZeroCocycle_zero false true
  funext t
  unfold relativePoleCechDifferential
  rw [Fin.sum_univ_two]
  simp only [show (0 : Fin 2).val = 0 from rfl, show (1 : Fin 2).val = 1 from rfl,
    pow_zero, pow_one, Pi.zero_apply, diagonalFamily_restrict]
  let h₂₁ := relativeTuple_le_diagonal t 1 false
  let h₂₂ := relativeTuple_le_diagonal t 1 true
  let h₁₁ := relativeTuple_le_diagonal t 0 false
  let h₁₂ := relativeTuple_le_diagonal t 0 true
  change (1 : ℤ) • pairOn P U z h₂₁ h₂₂ + (-1 : ℤ) • pairOn P U z h₁₁ h₁₂ = 0
  rw [one_zsmul, neg_one_zsmul]
  have h₁ := pairOn_cycle P U z hz h₁₁ h₁₂ h₂₂
  have h₂ := pairOn_cycle P U z hz h₁₁ h₂₁ h₂₂
  rw [hs true (t 0) (t 1) h₁₂ h₂₂, add_zero] at h₁
  rw [hs false (t 0) (t 1) h₁₁ h₂₁, zero_add] at h₂
  rw [← h₁, h₂, add_neg_cancel]

private theorem mixedPair_zero (z : RawCochain U 1) (hz : K.d 1 2 z = 0) (hs : ZeroOnSameBase z)
    (p q : Fin 5) {V : Opens CompactAmbient} (hp : V ≤ U (false, p)) (hq : V ≤ U (true, q)) :
    pairOn P U z hp hq = 0 := by
  have hd := (le_inf hp hq).trans (mixedCover_le_diagonal p q)
  let t := one p
  have he : pivotSet t = {p} := by
    ext j
    simp [pivotSet, t, Fin.eq_zero]
  have hV : V ≤ relativeAmbientIntersection false true (pivotSet t) := by
    rw [he]
    exact hd.trans inf_le_left
  have h₁ := congrArg (restrict P hV) (congrFun (diagonalFamily_zero z hz hs) t)
  change restrict P hV (pairOn P U z (relativeTuple_le_diagonal t 0 false)
    (relativeTuple_le_diagonal t 0 true)) = restrict P hV 0 at h₁
  rw [restrict_pairOn, map_zero] at h₁
  let hp' : V ≤ U (true, p) := hV.trans (relativeTuple_le_diagonal t 0 true)
  change pairOn P U z hp hp' = 0 at h₁
  have h₂ := pairOn_cycle P U z hz hp hp' hq
  rw [h₁, hs true p q hp' hq, zero_add] at h₂
  exact h₂

private theorem residualCochain_zero (z : RawCochain U 1) (hz : K.d 1 2 z = 0) (hs : ZeroOnSameBase z) : z = 0 := by
  have hz' (a b : AmbientChartIndex) {V : Opens CompactAmbient}
      (ha : V ≤ U a) (hb : V ≤ U b) : pairOn P U z ha hb = 0 := by
    obtain ⟨ab, ap⟩ := a
    obtain ⟨bb, bp⟩ := b
    cases ab <;> cases bb
    · exact hs false ap bp ha hb
    · exact mixedPair_zero z hz hs ap bp ha hb
    · have hc := pairOn_cycle P U z hz ha hb ha
      rw [hs true ap ap ha ha, mixedPair_zero z hz hs bp ap hb ha, add_zero] at hc
      exact hc.symm
    · exact hs true ap bp ha hb
  let e := Cech.Cochains.TopologicalSpace.cechCochainAddEquiv P U 1
  apply e.injective
  funext t
  have h : t = two (t 0) (t 1) := by funext k; fin_cases k <;> rfl
  let a := t 0
  let b := t 1
  let V := TupleOpen U t
  let ha := tupleOpen_le U t 0
  let hb := tupleOpen_le U t 1
  have he : e z t = pairOn P U z (V := V) ha hb := by
    change e z t = cochainOn P U z (two a b) (two_le U ha hb)
    rw [← cochainOn_congr P U z (le_rfl : V ≤ TupleOpen U t) (two_le U ha hb) h]
    exact (restrict_self P V (e z t)).symm
  rw [he, e.map_zero, Pi.zero_apply]
  exact hz' a b ha hb

private def combineBasePrimitives (v : ∀ b, RelativePoleCochains b false 0) : RawCochain U 0 :=
  (Cech.Cochains.TopologicalSpace.cechCochainAddEquiv P U 0).symm (fun t =>
    let a := t 0
    let s := fun k => (t k).2
    have e : t = Prod.mk a.1 ∘ s := by funext k; fin_cases k; exact (Prod.eta a).symm
    have ht : TupleOpen U t ≤ relativeAmbientIntersection a.1 false (pivotSet s) :=
      ((congrArg (TupleOpen U) e).trans (ambientProjectiveCover_fixedBase_tuple a.1 s)).le
    restrict P ht (v a.1 s))

private theorem combineBasePrimitives_onBase (v : ∀ b, RelativePoleCochains b false 0) (b : Bool) :
    onBaseChart b (combineBasePrimitives v) = v b := by
  funext t
  have hR : relativeAmbientIntersection b false (pivotSet t) ≤ TupleOpen U (Prod.mk b ∘ t) :=
    (ambientProjectiveCover_fixedBase_tuple b t).ge
  change restrict P hR ((Cech.Cochains.TopologicalSpace.cechCochainAddEquiv P U 0)
    (combineBasePrimitives v) (Prod.mk b ∘ t)) = v b t
  unfold combineBasePrimitives
  rw [AddEquiv.apply_symm_apply, restrict_restrict]
  exact restrict_self P (relativeAmbientIntersection b false (pivotSet t)) (v b t)

private theorem onBaseChart_eq_zero (z : RawCochain U 1) (h : ∀ b, onBaseChart b z = 0) : ZeroOnSameBase z := by
  intro b p q V hp hq
  let t := two p q
  have hV : V ≤ relativeAmbientIntersection b false (pivotSet t) := by
    rw [← ambientProjectiveCover_fixedBase_tuple]
    exact le_tupleOpen U (fun j => by fin_cases j <;> assumption)
  have he : Prod.mk b ∘ t = two (b, p) (b, q) := by
    funext k
    fin_cases k <;> rfl
  have hzero := congrArg (restrict P hV) (congrFun (h b) t)
  change restrict P hV (cochainOn P U z (Prod.mk b ∘ t) _) = restrict P hV 0 at hzero
  unfold cochainOn at hzero
  rw [restrict_restrict, map_zero] at hzero
  exact (cochainOn_congr P U z (two_le U hp hq) _ he.symm).trans hzero

private theorem onBaseChart_sub (b : Bool) (z w : RawCochain U 1) :
    onBaseChart b (z - w) = onBaseChart b z - onBaseChart b w := by
  funext t
  unfold onBaseChart rawCochainToRelative cochainOn
  rw [map_sub]
  change restrict P _ (_ - _) = _
  rw [map_sub]
  rfl

theorem analyticSimplePoleOriginalCoverCocycles_boundary (z : RawCochain U 1) (hz : K.d 1 2 z = 0) :
    ∃ v : RawCochain U 0, K.d 0 1 v = z := by
  choose v hv using fun b => onBaseChart_boundary b z hz
  let v' := combineBasePrimitives v
  let w : RawCochain U 1 := z - K.d 0 1 v'
  have hc : K.d 1 2 (K.d 0 1 v') = 0 := ConcreteCategory.congr_hom (K.d_comp_d 0 1 2) v'
  have hw : K.d 1 2 w = 0 := by
    change (K.d 1 2).hom (z - K.d 0 1 v') = 0
    rw [map_sub, hz, hc, sub_zero]
  have hr (b : Bool) : onBaseChart b w = 0 := by
    change onBaseChart b (z - K.d 0 1 v') = 0
    rw [onBaseChart_sub]
    have he : onBaseChart b (K.d 0 1 v') = relativePoleCechDifferential b false 0 (onBaseChart b v') :=
      rawCochainToRelative_d U b false (Prod.mk b) (fixedBaseCover_le b) v'
    rw [he, combineBasePrimitives_onBase, hv b]
    funext t
    let u : Sections P (relativeAmbientIntersection b false (pivotSet t)) := onBaseChart b z t
    exact sub_self u
  exact ⟨v', (sub_eq_zero.mp (residualCochain_zero w hw (onBaseChart_eq_zero w hr))).symm⟩

/-- The native first cohomology of the analytic degree-four simple-pole
sheaf on the compact ambient projective bundle vanishes. -/
theorem ambientSimplePoleH1_isZero :
    IsZero ((Sheaf.functorH.{0} (Opens.grothendieckTopology CompactAmbient) 1).obj (ambientPoleAdditiveSheaf 4 1)) := by
  let e := (cechComplexFunctor U).mapIso (Functor.isoWhiskerRight (ambientPoleUnderlyingIso 4 1 ∅)
    (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}))
  let j := (HomologicalComplex.homologyFunctor _ _ 1).mapIso e
  have hK : K.ExactAt 1 := additiveCochain_exactAt_of_boundaries K 0 analyticSimplePoleOriginalCoverCocycles_boundary
  exact hK.isZero_homology.of_iso (j.trans (ambientPoleCoverCechComparison 4 1 0)).symm

#print axioms analyticSimplePoleOriginalCoverCocycles_boundary
#print axioms ambientSimplePoleH1_isZero

end

end MumfordUpstream.CubicAmbientTopology
