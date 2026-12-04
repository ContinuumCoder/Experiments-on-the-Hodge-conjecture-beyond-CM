import MumfordUpstream.CubicAnalyticRelativeVelocityFrames
import MumfordUpstream.CubicAnalyticPoleHomogeneousTransition
import MumfordUpstream.CubicAnalyticPoleVolumeReconstruction
import MumfordUpstream.CubicAnalyticPoleScalarFrame

/-! # Relative negative-twist coordinates for sections of the actual pole sheaf -/

namespace MumfordUpstream.CubicAnalyticRelativePoleFrames

open TopologicalSpace Set
open CategoryTheory Opposite
open CubicAmbientTopology CubicAnalyticRelativeVelocityFrames
open CubicAnalyticRelativeCharts CubicAnalyticRelativeFrame
open CubicAnalyticRelativeCech CubicAnalyticRelativeEuler
open OAI.AlgebraicGeometry.Comparison.Betti
open Laurent.SectorTo.Dolbeault

noncomputable section

set_option synthInstance.maxHeartbeats 160000

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

abbrev RelativePoleSections (b punctured : Bool) (s : Finset (Fin 5)) :=
  ↥(ambientPoleFormsOnOpen 4 1 ∅ (relativeAmbientIntersection b punctured s))

abbrev RelativePoleCoefficients (punctured : Bool) (s : Finset (Fin 5)) :=
  FibreSections punctured s (-2) × (Fin 5 → FibreSections punctured s (-1))

def relativePoleFrame (b punctured : Bool) (p : Fin 5) (s : Finset (Fin 5)) (hp : p ∈ s) :
    RelativePoleSections b punctured s ≃+
      (FibreSections punctured s (-2) × (NormalizedIndex p → FibreSections punctured s (-1))) :=
  (localPoleChartLinearEquiv (b, p) (relativeAmbientIntersection b punctured s)
    (relativeAmbientIntersection_subset_chart b punctured p s hp) 4 1).symm.toAddEquiv.trans
    ((volumeDualSectionEquiv (normalizedPatchFrame p) (Domain b punctured p s)).trans
      (relativeVelocityFrame b punctured p s hp))

def relativePoleToCoefficients (b punctured : Bool) (p : Fin 5) (s : Finset (Fin 5)) (hp : p ∈ s) :
    RelativePoleSections b punctured s →+ RelativePoleCoefficients punctured s where
  toFun z := ((relativePoleFrame b punctured p s hp z).1, fun q =>
    if h : q = p then 0 else (relativePoleFrame b punctured p s hp z).2 ⟨q, h⟩)
  map_zero' := by
    rw [(relativePoleFrame b punctured p s hp).map_zero]
    apply Prod.ext
    · rfl
    · funext q
      by_cases h : q = p <;> simp only [h, dite_true, dite_false, Pi.zero_apply, Prod.snd_zero]
  map_add' z w := by
    rw [(relativePoleFrame b punctured p s hp).map_add]
    apply Prod.ext
    · rfl
    · funext q
      by_cases h : q = p <;> simp [h]

abbrev radialProjection (punctured : Bool) (p : Fin 5) (s : Finset (Fin 5)) (hp : p ∈ s) :=
  radialChartProjection punctured s (-2) p hp

abbrev radialInclusion (punctured : Bool) (s : Finset (Fin 5)) :
    FibreSections punctured s (-2) →ₗ[ℂ] (Fin 5 → FibreSections punctured s (-1)) :=
  relativeAnalyticEulerMap punctured s (-2)

private theorem relativeSection_ext {punctured : Bool} {s : Finset (Fin 5)} {d : ℤ}
    {f g : FibreSections punctured s d} (h : ∀ x, f.val.val x = g.val.val x) : f = g := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  exact h x

private theorem radialProjection_sub (punctured : Bool) (p : Fin 5) (s : Finset (Fin 5))
    (hp : p ∈ s) (a c : Fin 5 → FibreSections punctured s (-1)) :
    radialProjection punctured p s hp (a - c) =
      radialProjection punctured p s hp a - radialProjection punctured p s hp c := by
  let f := radialProjection punctured p s hp
  funext q
  apply relativeSection_ext
  intro x
  let ev (z : NormalizedIndex p → FibreSections punctured s (-2 + 1)) : ℂ := (z q).val.val x
  have h := (congrArg ev (f.map_add (a - c) c)).symm.trans
    (congrArg (fun v => ev (f v)) (sub_add_cancel a c))
  change ev (f (a - c)) + ev (f c) = ev (f a) at h
  exact eq_sub_iff_add_eq.mpr h

def relativePoleFromCoefficients (b punctured : Bool) (p : Fin 5) (s : Finset (Fin 5)) (hp : p ∈ s) :
    RelativePoleCoefficients punctured s →+ RelativePoleSections b punctured s where
  toFun z := (relativePoleFrame b punctured p s hp).symm (z.1, radialProjection punctured p s hp z.2)
  map_zero' := by
    change (relativePoleFrame b punctured p s hp).symm (0, (radialProjection punctured p s hp) 0) = 0
    rw [(radialProjection punctured p s hp).map_zero]
    exact (relativePoleFrame b punctured p s hp).symm.map_zero
  map_add' z w := by
    change _ = (relativePoleFrame b punctured p s hp).symm (z.1, radialProjection punctured p s hp z.2) +
      (relativePoleFrame b punctured p s hp).symm (w.1, radialProjection punctured p s hp w.2)
    rw [← (relativePoleFrame b punctured p s hp).symm.map_add]
    apply congrArg (relativePoleFrame b punctured p s hp).symm
    exact Prod.ext rfl ((radialProjection punctured p s hp).map_add z.2 w.2)

set_option maxHeartbeats 1450000 in
theorem relativePole_roundtrip (b punctured : Bool) (p : Fin 5) (s : Finset (Fin 5)) (hp : p ∈ s)
    (z : RelativePoleSections b punctured s) :
    relativePoleFromCoefficients b punctured p s hp (relativePoleToCoefficients b punctured p s hp z) = z := by
  let f := relativePoleFrame b punctured p s hp
  let c := relativePoleToCoefficients b punctured p s hp z
  change f.symm (c.1, radialProjection punctured p s hp c.2) = z
  apply f.injective
  rw [AddEquiv.apply_symm_apply]
  apply Prod.ext
  · rfl
  funext q
  have hp₀ : c.2 p = 0 := dite_eq_left rfl
  have hq : c.2 q.val = (f z).2 q := dite_eq_right q.property
  change radialChartProjection punctured s (-2) p hp c.2 q = _
  rw [radialChartProjection_apply, hp₀, hq, (coordinatePivotEquiv punctured s (-2) p hp).symm.map_zero,
    (coordinateMultiply punctured s (-2) q.val).map_zero]
  apply relativeSection_ext
  intro x
  exact sub_zero (((f z).2 q).val.val x)

set_option maxHeartbeats 1250000 in
theorem relativePoleFromCoefficients_eq_of_radial (b punctured : Bool) (p : Fin 5)
    (s : Finset (Fin 5)) (hp : p ∈ s) (a c : RelativePoleCoefficients punctured s)
    (hb : a.1 = c.1) (hr : ∃ r, a.2 - c.2 = radialInclusion punctured s r) :
    relativePoleFromCoefficients b punctured p s hp a = relativePoleFromCoefficients b punctured p s hp c := by
  apply congrArg (relativePoleFrame b punctured p s hp).symm
  apply Prod.ext
  · exact hb
  change radialProjection punctured p s hp a.2 = radialProjection punctured p s hp c.2
  apply sub_eq_zero.mp
  rw [← radialProjection_sub punctured p s hp a.2 c.2]
  obtain ⟨r, h⟩ := hr
  rw [h]
  apply LinearMap.mem_ker.mp
  rw [← show LinearMap.range (radialInclusion punctured s) =
    LinearMap.ker (radialProjection punctured p s hp) from radialChartProjection_exact punctured s (-2) p hp]
  exact ⟨r, rfl⟩

private abbrev actualVelocityAt (b punctured : Bool) (p : Fin 5) (s : Finset (Fin 5))
    (hp : p ∈ s) (z : RelativePoleSections b punctured s) (x : CoordinateDomain punctured s) :=
  actualSimplePoleVelocity b p (relativeAmbientIntersection b punctured s)
    (relativeAmbientIntersection_subset_chart b punctured p s hp) z
    (relativeConeVelocityPoint b punctured p s hp x)

theorem relativePoleToCoefficients_base_value (b punctured : Bool) (p : Fin 5)
    (s : Finset (Fin 5)) (hp : p ∈ s) (z : RelativePoleSections b punctured s) (x : CoordinateDomain punctured s) :
    (relativePoleToCoefficients b punctured p s hp z).1.val.val x =
      simplePoleBaseCoefficient p (x.val none, fun j => x.val (some j)) (actualVelocityAt b punctured p s hp z x) :=
  relativeVelocityFrame_base_value b punctured p s hp
    (volumeDualSection (normalizedPatchFrame p) (Domain b punctured p s)
      ((localPoleChartLinearEquiv (b, p) (relativeAmbientIntersection b punctured s)
        (relativeAmbientIntersection_subset_chart b punctured p s hp) 4 1).symm z)) x

theorem relativePoleToCoefficients_fibre_value (b punctured : Bool) (p q : Fin 5)
    (s : Finset (Fin 5)) (hp : p ∈ s) (z : RelativePoleSections b punctured s) (x : CoordinateDomain punctured s) :
    ((relativePoleToCoefficients b punctured p s hp z).2 q).val.val x =
      simplePoleFibreCoefficient p (x.val none, fun j => x.val (some j)) (actualVelocityAt b punctured p s hp z x) q := by
  by_cases h : q = p
  · subst q
    have hpivot : (relativePoleToCoefficients b punctured p s hp z).2 p = 0 := dite_eq_left rfl
    rw [hpivot]
    change 0 = _ * (affineVelocity p (actualVelocityAt b punctured p s hp z x)).2 p
    rw [affineVelocity_at_pivot, mul_zero]
  · have hnot : (relativePoleToCoefficients b punctured p s hp z).2 q = (relativePoleFrame b punctured p s hp z).2 ⟨q, h⟩ := dite_eq_right h
    rw [hnot]
    exact relativeVelocityFrame_fibre_value b punctured p s hp
      (volumeDualSection (normalizedPatchFrame p) (Domain b punctured p s)
        ((localPoleChartLinearEquiv (b, p) (relativeAmbientIntersection b punctured s)
          (relativeAmbientIntersection_subset_chart b punctured p s hp) 4 1).symm z)) ⟨q, h⟩ x

def relativePoleRestrict (b punctured : Bool) {s t : Finset (Fin 5)} (h : s ⊆ t) :
    RelativePoleSections b punctured s →+ RelativePoleSections b punctured t :=
  ((ambientPolePresheaf 4 1 ∅).map (homOfLE (relativeAmbientIntersection_antitone b punctured h)).op).hom.toAddMonoidHom

def relativeCoefficientRestrict (punctured : Bool) {s t : Finset (Fin 5)} (h : s ⊆ t) :
    RelativePoleCoefficients punctured s →+ RelativePoleCoefficients punctured t where
  toFun c := (relativeSectionRestrict punctured (-2) h c.1, fun j => relativeSectionRestrict punctured (-1) h (c.2 j))
  map_zero' := Prod.ext ((relativeSectionRestrict punctured (-2) h).map_zero)
    (funext fun _ => (relativeSectionRestrict punctured (-1) h).map_zero)
  map_add' a c := Prod.ext ((relativeSectionRestrict punctured (-2) h).map_add a.1 c.1)
    (funext fun j => (relativeSectionRestrict punctured (-1) h).map_add (a.2 j) (c.2 j))

set_option maxHeartbeats 1550000 in
theorem relativePoleToCoefficients_restrict (b punctured : Bool) (p : Fin 5)
    {s t : Finset (Fin 5)} (h : s ⊆ t) (hp : p ∈ s) (z : RelativePoleSections b punctured s) :
    relativePoleToCoefficients b punctured p t (h hp) (relativePoleRestrict b punctured h z) =
      relativeCoefficientRestrict punctured h (relativePoleToCoefficients b punctured p s hp z) := by
  let hW := relativeAmbientIntersection_antitone b punctured h
  let hU : Domain b punctured p t ≤ Domain b punctured p s := fun _ hy => hW hy
  let hD : CoordinateDomain punctured t ≤ CoordinateDomain punctured s :=
    laurentCoordinateDomain_antitone (punctures_mono punctured h)
  let z' := relativePoleRestrict b punctured h z
  have hvel (x : CoordinateDomain punctured t) :
      actualVelocityAt b punctured p t (h hp) z' x =
        actualVelocityAt b punctured p s hp z ⟨x.val, hD x.property⟩ := by
    let ys := relativeConeVelocityPoint b punctured p s hp ⟨x.val, hD x.property⟩
    let yt := relativeConeVelocityPoint b punctured p t (h hp) x
    have e : Opens.inclusion hU yt = ys := by
      apply Subtype.ext
      exact (relativeConeVelocityPoint_value b punctured p t (h hp) x).trans
        (relativeConeVelocityPoint_value b punctured p s hp ⟨x.val, hD x.property⟩).symm
    let v := (localPoleChartLinearEquiv (b, p) (relativeAmbientIntersection b punctured s)
      (relativeAmbientIntersection_subset_chart b punctured p s hp) 4 1).symm z
    let v' := (localPoleChartLinearEquiv (b, p) (relativeAmbientIntersection b punctured t)
      (relativeAmbientIntersection_subset_chart b punctured p t (h hp)) 4 1).symm z'
    have hv : v' = holomorphicOpenRestriction hU 4 v :=
      localPoleChartNumerator_restrict (b, p) (relativeAmbientIntersection b punctured s)
        (relativeAmbientIntersection_subset_chart b punctured p s hp) 4 1 hW z
    change (volumeDualSection (normalizedPatchFrame p) (Domain b punctured p t) v').val yt =
      (volumeDualSection (normalizedPatchFrame p) (Domain b punctured p s) v).val ys
    rw [hv, volumeDualSection_restrict]
    exact congrArg (volumeDualSection (normalizedPatchFrame p) (Domain b punctured p s) v).val e
  apply Prod.ext
  · apply relativeSection_ext
    intro x
    change (relativePoleToCoefficients b punctured p t (h hp) z').1.val.val x =
      (relativeSectionRestrict punctured (-2) h (relativePoleToCoefficients b punctured p s hp z).1).val.val x
    rw [relativeSectionRestrict_apply, relativePoleToCoefficients_base_value, relativePoleToCoefficients_base_value]
    exact congrArg (simplePoleBaseCoefficient p (x.val none, fun j => x.val (some j))) (hvel x)
  · funext j
    apply relativeSection_ext
    intro x
    change ((relativePoleToCoefficients b punctured p t (h hp) z').2 j).val.val x =
      (relativeSectionRestrict punctured (-1) h ((relativePoleToCoefficients b punctured p s hp z).2 j)).val.val x
    rw [relativeSectionRestrict_apply, relativePoleToCoefficients_fibre_value, relativePoleToCoefficients_fibre_value]
    exact congrArg (fun v => simplePoleFibreCoefficient p (x.val none, fun j => x.val (some j)) v j) (hvel x)

private theorem polePointPivot_ne_zero (punctured : Bool) {s : Finset (Fin 5)} (p : Fin 5)
    (hp : p ∈ s) (x : CoordinateDomain punctured s) : x.val (some p) ≠ 0 := by
  exact (mem_laurentCoordinateDomain (punctures punctured s) x.val).mp x.property _
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1850000 in
private theorem actualVelocityAt_change (b punctured : Bool) (p q : Fin 5) (s : Finset (Fin 5))
    (hp : p ∈ s) (hq : q ∈ s) (z : RelativePoleSections b punctured s) (x : CoordinateDomain punctured s) :
    let cone := (x.val none, fun j => x.val (some j))
    let vp := actualVelocityAt b punctured p s hp z x
    let vq := actualVelocityAt b punctured q s hq z x
    simplePoleBaseCoefficient q cone vq = simplePoleBaseCoefficient p cone vp ∧
      simplePoleFibreCoefficient q cone vq =
        simplePoleFibreCoefficient p cone vp - (simplePoleFibreCoefficient p cone vp q / x.val (some q)) • cone.2 := by
  let W := relativeAmbientIntersection b punctured s
  let hWp := relativeAmbientIntersection_subset_chart b punctured p s hp
  let hWq := relativeAmbientIntersection_subset_chart b punctured q s hq
  let cone := (x.val none, fun j => x.val (some j))
  let yp := relativeConeVelocityPoint b punctured p s hp x
  let yq := relativeConeVelocityPoint b punctured q s hq x
  have hp₁ : homogeneousChartLift p cone ∈ Domain b punctured p s := by
    rw [← relativeConeVelocityPoint_value b punctured p s hp x]
    exact yp.property
  have hq₁ : homogeneousChartLift q cone ∈ Domain b punctured q s := by
    rw [← relativeConeVelocityPoint_value b punctured q s hq x]
    exact yq.property
  have ep : (⟨homogeneousChartLift p cone, hp₁⟩ : Domain b punctured p s) = yp :=
    Subtype.ext (relativeConeVelocityPoint_value b punctured p s hp x).symm
  have eq : (⟨homogeneousChartLift q cone, hq₁⟩ : Domain b punctured q s) = yq :=
    Subtype.ext (relativeConeVelocityPoint_value b punctured q s hq x).symm
  have h := actualSimplePoleVelocity_overlap b p q W hWp hWq z cone
    (polePointPivot_ne_zero punctured p hp x) (polePointPivot_ne_zero punctured q hq x) hp₁
  let vp := actualSimplePoleVelocity b p W hWp z ⟨homogeneousChartLift p cone, hp₁⟩
  let vq := actualSimplePoleVelocity b q W hWq z ⟨homogeneousChartLift q cone, hq₁⟩
  change simplePoleBaseCoefficient q cone vq = simplePoleBaseCoefficient p cone vp ∧
    simplePoleFibreCoefficient q cone vq =
       simplePoleFibreCoefficient p cone vp - (simplePoleFibreCoefficient p cone vp q / x.val (some q)) • cone.2 at h
  have hVp : vp = actualVelocityAt b punctured p s hp z x := congrArg (actualSimplePoleVelocity b p W hWp z) ep
  have hVq : vq = actualVelocityAt b punctured q s hq z x := congrArg (actualSimplePoleVelocity b q W hWq z) eq
  rw [hVp, hVq] at h
  exact h

set_option maxHeartbeats 1750000 in
/-- The actual relative simple-pole coefficients are independent of the
chosen pivot modulo the radial Euler relation. -/
theorem relativePoleToCoefficients_change (b punctured : Bool) (p q : Fin 5)
    (s : Finset (Fin 5)) (hp : p ∈ s) (hq : q ∈ s) (z : RelativePoleSections b punctured s) :
    let a := relativePoleToCoefficients b punctured p s hp z
    let c := relativePoleToCoefficients b punctured q s hq z
    c.1 = a.1 ∧ ∃ r, c.2 - a.2 = radialInclusion punctured s r := by
  let a := relativePoleToCoefficients b punctured p s hp z
  let c := relativePoleToCoefficients b punctured q s hq z
  refine ⟨?_, ?_⟩
  · apply relativeSection_ext
    intro x
    show (relativePoleToCoefficients b punctured q s hq z).1.val.val x =
      (relativePoleToCoefficients b punctured p s hp z).1.val.val x
    rw [relativePoleToCoefficients_base_value, relativePoleToCoefficients_base_value]
    exact (actualVelocityAt_change b punctured p q s hp hq z x).1
  · let r := -((coordinatePivotEquiv punctured s (-2) q hq).symm (a.2 q))
    refine ⟨r, ?_⟩
    funext j
    apply relativeSection_ext
    intro x
    change (c.2 j).val.val x - (a.2 j).val.val x =
      (coordinateMultiply punctured s (-2) j r).val.val x
    have hr : r.val.val x = -((x.val (some q))⁻¹ * (a.2 q).val.val x) := by
      change -(((coordinatePivotEquiv punctured s (-2) q hq).symm (a.2 q)).val.val x) = _
      rw [coordinatePivotEquiv_symm_apply]
    rw [coordinateMultiply_apply, hr]
    change ((relativePoleToCoefficients b punctured q s hq z).2 j).val.val x -
      ((relativePoleToCoefficients b punctured p s hp z).2 j).val.val x =
      x.val (some j) * -((x.val (some q))⁻¹ * ((relativePoleToCoefficients b punctured p s hp z).2 q).val.val x)
    rw [relativePoleToCoefficients_fibre_value, relativePoleToCoefficients_fibre_value, relativePoleToCoefficients_fibre_value]
    have h := congrFun (actualVelocityAt_change b punctured p q s hp hq z x).2 j
    change _ = _ - (_ / x.val (some q)) * x.val (some j) at h
    rw [h, div_eq_mul_inv]
    ring

set_option maxHeartbeats 1600000 in
theorem relativePoleFromCoefficients_eq_iff (b punctured : Bool) (p : Fin 5)
    (s : Finset (Fin 5)) (hp : p ∈ s) (a c : RelativePoleCoefficients punctured s) :
    relativePoleFromCoefficients b punctured p s hp a = relativePoleFromCoefficients b punctured p s hp c ↔
      a.1 = c.1 ∧ ∃ r, a.2 - c.2 = radialInclusion punctured s r := by
  constructor
  · intro h
    let f := relativePoleFrame b punctured p s hp
    let g := radialProjection punctured p s hp
    have he : f.symm (a.1, g a.2) = f.symm (c.1, g c.2) := h
    have h' := f.symm.injective he
    refine ⟨congrArg (fun x : FibreSections punctured s (-2) ×
      (NormalizedIndex p → FibreSections punctured s (-1)) => x.1) h', ?_⟩
    have hr : g (a.2 - c.2) = 0 := (radialProjection_sub punctured p s hp a.2 c.2).trans
      (sub_eq_zero.mpr (congrArg (fun x : FibreSections punctured s (-2) ×
        (NormalizedIndex p → FibreSections punctured s (-1)) => x.2) h'))
    have hm := LinearMap.mem_ker.mpr hr
    rw [← show LinearMap.range (radialInclusion punctured s) =
      LinearMap.ker g from radialChartProjection_exact punctured s (-2) p hp] at hm
    obtain ⟨r, hr⟩ := hm
    exact ⟨r, hr.symm⟩
  · rintro ⟨h, hr⟩
    exact relativePoleFromCoefficients_eq_of_radial b punctured p s hp a c h hr

private theorem relativeCoefficientRestrict_radial (punctured : Bool) {s t : Finset (Fin 5)} (h : s ⊆ t)
    (r : FibreSections punctured s (-2)) :
    relativeCoefficientRestrict punctured h (0, radialInclusion punctured s r) =
      (0, radialInclusion punctured t (relativeSectionRestrict punctured (-2) h r)) := by
  apply Prod.ext ((relativeSectionRestrict punctured (-2) h).map_zero)
  funext j
  exact (coordinateMultiply_restrict punctured h (-2) j r).symm

set_option maxHeartbeats 1950000 in
theorem relativePoleFromCoefficients_restrict (b punctured : Bool) {s t : Finset (Fin 5)}
    (h : s ⊆ t) (p q : Fin 5) (hp : p ∈ s) (hq : q ∈ t) (c : RelativePoleCoefficients punctured s) :
    relativePoleRestrict b punctured h (relativePoleFromCoefficients b punctured p s hp c) =
      relativePoleFromCoefficients b punctured q t hq (relativeCoefficientRestrict punctured h c) := by
  let g := relativePoleFromCoefficients b punctured p s hp
  let z := g c
  let a := relativePoleToCoefficients b punctured p s hp z
  let rW := relativePoleRestrict b punctured h
  let rC := relativeCoefficientRestrict punctured h
  let aq := relativePoleToCoefficients b punctured q t hq (rW z)
  let ap := relativePoleToCoefficients b punctured p t (h hp) (rW z)
  have hga : g a = g c := relativePole_roundtrip b punctured p s hp z
  obtain ⟨ha, r, hr⟩ := (relativePoleFromCoefficients_eq_iff b punctured p s hp a c).mp hga
  have ha' : a - c = (0, radialInclusion punctured s r) := Prod.ext (sub_eq_zero.mpr ha) hr
  have hc' : rC a - rC c = (0, radialInclusion punctured t (relativeSectionRestrict punctured (-2) h r)) := by
    have hh : rC (a - c) = rC a - rC c := by
      apply Prod.ext
      · apply relativeSection_ext
        intro x
        rfl
      · funext j
        apply relativeSection_ext
        intro x
        rfl
    exact hh.symm.trans ((congrArg rC ha').trans (relativeCoefficientRestrict_radial punctured h r))
  have hp' : ap = rC a := relativePoleToCoefficients_restrict b punctured p h hp z
  obtain ⟨hb, v, hv⟩ := relativePoleToCoefficients_change b punctured p q t (h hp) hq (rW z)
  have hq' : aq - ap = (0, radialInclusion punctured t v) := Prod.ext (sub_eq_zero.mpr hb) hv
  have hc : aq - rC c =
      (0, radialInclusion punctured t (v + relativeSectionRestrict punctured (-2) h r)) := by
    calc
      _ = (aq - ap) + (ap - rC c) := (sub_add_sub_cancel aq ap (rC c)).symm
      _ = (0, radialInclusion punctured t v) +
          (0, radialInclusion punctured t (relativeSectionRestrict punctured (-2) h r)) := by rw [hq', hp', hc']
      _ = _ := Prod.ext (add_zero (0 : FibreSections punctured t (-2)))
          ((radialInclusion punctured t).map_add _ _).symm
  have hpole : relativePoleFromCoefficients b punctured q t hq aq =
      relativePoleFromCoefficients b punctured q t hq (rC c) :=
    relativePoleFromCoefficients_eq_of_radial b punctured q t hq aq (rC c)
      (sub_eq_zero.mp (congrArg Prod.fst hc))
      ⟨_, congrArg Prod.snd hc⟩
  exact (relativePole_roundtrip b punctured q t hq (rW z)).symm.trans hpole

#print axioms relativePoleFrame
#print axioms relativePole_roundtrip
#print axioms relativePoleFromCoefficients_eq_of_radial
#print axioms relativePoleToCoefficients_restrict
#print axioms relativePoleToCoefficients_change
#print axioms relativePoleFromCoefficients_restrict

end

end MumfordUpstream.CubicAnalyticRelativePoleFrames
