import MumfordUpstream.CubicHomogeneousChart
import MumfordUpstream.CubicChartTopCoefficient
import MumfordUpstream.CubicTopNumeratorTransition
import MumfordUpstream.CubicHomogeneousBaseChange
import MumfordUpstream.CubicAmbientAnalyticSign

/-! # Constructing a homogeneous numerator from actual affine coefficients -/

namespace MumfordUpstream.CubicAmbientTopology

open Mumford.Cubic MumfordUpstream.CubicProjectiveTopology
open Set Filter
open scoped ContDiff Topology

noncomputable section

private def patchCoordinateOrder (p : Fin 5) : Fin 5 ≃ ProjectivePatchIndex p :=
  Equiv.ofBijective (fun i => ⟨p.succ.succAbove i, Fin.succAbove_ne _ _⟩) (by
    constructor
    · intro i j h
      exact Fin.succAbove_right_injective (congrArg Subtype.val h)
    · intro x
      have hx : x.val ∈ Set.range p.succ.succAbove := by
        rw [Fin.range_succAbove]
        exact x.property
      obtain ⟨i, hi⟩ := hx
      exact ⟨i, Subtype.ext hi⟩)

private def orderedPatchCoordinates (p : Fin 5) : AmbientModel ≃ₗ[ℂ] (Fin 5 → ℂ) where
  toFun v i := modelToPatch p v (patchCoordinateOrder p i)
  invFun v := (modelToPatch p).symm (fun j => v ((patchCoordinateOrder p).symm j))
  left_inv v := by
    have h : (fun j => modelToPatch p v (patchCoordinateOrder p ((patchCoordinateOrder p).symm j))) =
        modelToPatch p v := by
      funext j
      rw [Equiv.apply_symm_apply]
    change (modelToPatch p).symm (fun j => modelToPatch p v
      (patchCoordinateOrder p ((patchCoordinateOrder p).symm j))) = v
    rw [h, ContinuousLinearEquiv.symm_apply_apply]
  right_inv v := by
    funext i
    change modelToPatch p ((modelToPatch p).symm fun j => v ((patchCoordinateOrder p).symm j))
      (patchCoordinateOrder p i) = v i
    rw [ContinuousLinearEquiv.apply_symm_apply, Equiv.symm_apply_apply]
  map_add' v w := by
    funext i
    rw [map_add]
    rfl
  map_smul' c v := by
    funext i
    rw [map_smul]
    rfl

/-- The coordinate frame on a patch, ordered by the base followed by the
remaining homogeneous fibre coordinates. -/
def normalizedPatchFrame (p : Fin 5) : Module.Basis (Fin 5) ℂ AmbientModel :=
  Module.Basis.ofEquivFun (orderedPatchCoordinates p)

private theorem orderedPatchCoordinates_base (p : Fin 5) (x : ℂ × Fibre) :
    orderedPatchCoordinates p ((modelToPatch p).symm (patchCoordinateExtraction p x)) 0 = x.1 := by
  change modelToPatch p ((modelToPatch p).symm (patchCoordinateExtraction p x)) (patchCoordinateOrder p 0) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have he : patchCoordinateOrder p 0 = MumfordUpstream.CubicRelativePurity.baseCoord p :=
    Subtype.ext (Fin.succ_succAbove_zero p)
  rw [he]
  rfl

private theorem orderedPatchCoordinates_fibre (p : Fin 5) (x : ℂ × Fibre) (i : Fin 4) :
    orderedPatchCoordinates p ((modelToPatch p).symm (patchCoordinateExtraction p x)) i.succ = x.2 (p.succAbove i) := by
  change modelToPatch p ((modelToPatch p).symm (patchCoordinateExtraction p x)) (patchCoordinateOrder p i.succ) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  have he : patchCoordinateOrder p i.succ = ⟨(p.succAbove i).succ,
      fun h => Fin.succAbove_ne p i (Fin.succ_injective _ h)⟩ := Subtype.ext (Fin.succ_succAbove_succ p i)
  rw [he]
  rfl

def homogeneousVolumeTangentsWithBase (t : ℂ × Fibre) (v : Fin 4 → Fibre) : Fin 5 → ℂ × Fibre :=
  Fin.cons t (fun j => (0, v j))

abbrev homogeneousVolumeTangents (v : Fin 4 → Fibre) : Fin 5 → ℂ × Fibre :=
  homogeneousVolumeTangentsWithBase (1, 0) v

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
/-- The determinant of the derivative of a homogeneous chart lift is the
homogeneous volume scaled by the fifth inverse power of its pivot. -/
theorem determinant_homogeneousChartLiftWithBase (p : Fin 5) (x t : ℂ × Fibre) (v : Fin 4 → Fibre) (hp : x.2 p ≠ 0) :
    (normalizedPatchFrame p).det (fun j => fderiv ℂ (homogeneousChartLift p) x (homogeneousVolumeTangentsWithBase t v j)) =
      t.1 * (-1 : ℂ) ^ p.val * (x.2 p)⁻¹ ^ 5 * Mumford.ProjectiveTopVolume.topVolume x.2 v := by
  let u := Units.mk0 (x.2 p) hp
  let w (j : Fin 4) := Mumford.ProjectiveVolumeContraction.chartLift x.2 (v j) p u
  let A := Matrix.of (fun i j : Fin 4 => w j (p.succAbove i))
  let e := normalizedPatchFrame p
  let m := e.toMatrix (fun j => fderiv ℂ (homogeneousChartLift p) x (homogeneousVolumeTangentsWithBase t v j))
  have hM (i j : Fin 5) : m i j = orderedPatchCoordinates p
      (fderiv ℂ (homogeneousChartLift p) x (homogeneousVolumeTangentsWithBase t v j)) i := by
    rw [show m i j = e.repr (fderiv ℂ (homogeneousChartLift p) x (homogeneousVolumeTangentsWithBase t v j)) i from rfl]
    rfl
  have hbase (j : Fin 5) : m 0 j = (homogeneousVolumeTangentsWithBase t v j).1 := by
    rw [hM, fderiv_homogeneousChartLift p _ _ hp, orderedPatchCoordinates_base]
  have hFibre (i j : Fin 4) : m i.succ j.succ = A i j := by
    rw [hM, fderiv_homogeneousChartLift p _ _ hp, orderedPatchCoordinates_fibre]
    rw [fderiv_normalizeFibre p _ _ hp]
    change (((x.2 p)⁻¹ • (v j) + (-(x.2 p)⁻¹ ^ 2 * (v j) p) • x.2) : Fibre) (p.succAbove i) = _
    simp only [A, Matrix.of_apply, w, Mumford.ProjectiveVolumeContraction.chartLift_apply, u,
      Units.val_inv_eq_inv_val, Units.val_mk0, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hdet : m.det = t.1 * A.det := by
    rw [Matrix.det_succ_row m (0 : Fin 5), Finset.sum_eq_single (0 : Fin 5)]
    · have h₀ : m 0 0 = t.1 := hbase 0
      have hsucc : (0 : Fin 5).succAbove = Fin.succ := funext Fin.zero_succAbove
      rw [h₀, hsucc]
      simp only [Fin.val_zero, add_zero, pow_zero, one_mul]
      apply congrArg (fun m => t.1 * Matrix.det m)
      ext i j
      exact hFibre i j
    · intro j _ hj
      have hz : m 0 j = 0 := by
        rw [hbase]
        revert hj
        refine Fin.cases ?_ (fun i => ?_) j
        · exact fun h => False.elim (h rfl)
        · intro
          rfl
      rw [hz, mul_zero, zero_mul]
    · simp
  have hnorm : ((x.2 p)⁻¹ • x.2 : Fibre) p = 1 := by simp [Pi.smul_apply, smul_eq_mul, hp]
  have hw (i : Fin 4) : w i p = 0 := Mumford.ProjectiveVolumeContraction.chartLift_at_pivot _ _ p u rfl
  have hco := Mumford.ProjectiveTopVolume.topVolume_cofactor ((x.2 p)⁻¹ • x.2) w p hnorm hw
  have ht := Mumford.ProjectiveTopVolume.topVolume_chart_transition x.2 v p u
  change Mumford.ProjectiveTopVolume.topVolume ((x.2 p)⁻¹ • x.2) w = _ at ht
  simp only [u, Units.val_inv_eq_inv_val, Units.val_mk0] at ht
  have hen : (-1 : ℂ) ^ p.val * (-1 : ℂ) ^ p.val = 1 := by fin_cases p <;> norm_num
  change m.det = _
  rw [hdet]
  calc
    t.1 * A.det = t.1 * ((-1 : ℂ) ^ p.val * ((-1 : ℂ) ^ p.val * A.det)) := by rw [← mul_assoc ((-1 : ℂ) ^ p.val), hen, one_mul]
    _ = _ := by rw [← hco, ht]; ring

theorem determinant_homogeneousChartLift (p : Fin 5) (x : ℂ × Fibre) (v : Fin 4 → Fibre) (hp : x.2 p ≠ 0) :
    (normalizedPatchFrame p).det (fun j => fderiv ℂ (homogeneousChartLift p) x (homogeneousVolumeTangents v j)) =
      (-1 : ℂ) ^ p.val * (x.2 p)⁻¹ ^ 5 * Mumford.ProjectiveTopVolume.topVolume x.2 v := by
  simpa only [homogeneousVolumeTangents, Prod.fst, one_mul] using
    determinant_homogeneousChartLiftWithBase p x (1, 0) v hp

def numeratorOnHomogeneousChart (b : Bool) (p : Fin 5) (S : Set CompactAmbient)
    (form : GloballyRepresentedPoleForms 5 2 S) (x : ℂ × Fibre) : ℂ :=
  (-1 : ℂ) ^ p.val * x.2 p *
    globalChartNumeratorValue (b, p) 5 2 S form (normalizedPatchFrame p) (homogeneousChartLift p x)

private theorem numeratorOnHomogeneousChart_contDiffOn (b : Bool) (p : Fin 5) (S : Set CompactAmbient)
    (form : GloballyRepresentedPoleForms 5 2 S) :
    ContDiffOn ℂ ∞ (numeratorOnHomogeneousChart b p S form) {x | x.2 p ≠ 0} := by
  apply ContDiffOn.mul
  · have hp : ContDiff ℂ ∞ (fun t : ℂ × Fibre => t.2 p) :=
      ((ContinuousLinearMap.proj p : Fibre →L[ℂ] ℂ).comp
        (ContinuousLinearMap.snd ℂ ℂ Fibre)).contDiff
    exact ((contDiff_const : ContDiff ℂ ∞ (fun _ : ℂ × Fibre => (-1 : ℂ) ^ p.val)).mul hp).contDiffOn
  · exact (globalChartNumeratorValue_contDiff (b, p) 5 2 S form (normalizedPatchFrame p)).comp_contDiffOn
      (homogeneousChartLift_contDiffOn p ∞)

private theorem numeratorOnHomogeneousChart_smul (b : Bool) (p : Fin 5) (S : Set CompactAmbient)
    (form : GloballyRepresentedPoleForms 5 2 S) (h c : ℂ) (v : Fibre) (hc : c ≠ 0) :
    numeratorOnHomogeneousChart b p S form (h, c • v) = c * numeratorOnHomogeneousChart b p S form (h, v) := by
  rw [numeratorOnHomogeneousChart, numeratorOnHomogeneousChart, homogeneousChartLift_smul _ _ _ _ hc]
  change (-1 : ℂ) ^ p.val * (c * v p) * _ = _
  ring

theorem homogeneousChartLift_sameBase (b : Bool) (p q : Fin 5) (x : ℂ × Fibre)
    (hp : x.2 p ≠ 0) (hq : x.2 q ≠ 0) :
    homogeneousChartLift p x ∈ transitionOpen (b, p) (b, q) ∧
      chartTransition (b, p) (b, q) (homogeneousChartLift p x) = homogeneousChartLift q x := by
  let a := (b, p)
  let a' := (b, q)
  let w : FibreNonzero := ⟨x.2, fun h => hp (congrFun h p)⟩
  have hEq : ambientChartParametrization a (homogeneousChartLift p x) =
      ambientChartParametrization a' (homogeneousChartLift q x) :=
    (homogeneousChartLift_parametrization a x.1 w hp).trans (homogeneousChartLift_parametrization a' x.1 w hq).symm
  refine ⟨?_, ?_⟩
  · change homogeneousChartLift p x ∈ ((ambientAnalyticChart a).symm.trans (ambientAnalyticChart a')).source
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, ambientAnalyticChart_target,
      mem_inter_iff]
    simp only [mem_univ, true_and, mem_preimage]
    rw [ambientAnalyticChart_symm_apply, hEq, ambientAnalyticChart_source]
    exact mem_range_self _
  · change ((ambientAnalyticChart a).symm.trans (ambientAnalyticChart a')) (homogeneousChartLift p x) = _
    rw [OpenPartialHomeomorph.trans_apply, ambientAnalyticChart_symm_apply, hEq,
      ← ambientAnalyticChart_symm_apply a' (homogeneousChartLift q x)]
    apply (ambientAnalyticChart a').right_inv
    rw [ambientAnalyticChart_target]
    exact mem_univ _

theorem homogeneousChartLift_fderiv_sameBase (b : Bool) (p q : Fin 5) (x : ℂ × Fibre)
    (hp : x.2 p ≠ 0) (hq : x.2 q ≠ 0) (v : ℂ × Fibre) :
    fderiv ℂ (chartTransition (b, p) (b, q)) (homogeneousChartLift p x)
      (fderiv ℂ (homogeneousChartLift p) x v) = fderiv ℂ (homogeneousChartLift q) x v := by
  let V := transitionOpen (b, p) (b, q)
  let y := homogeneousChartLift p x
  have hy := (homogeneousChartLift_sameBase b p q x hp hq).1
  have hd : DifferentiableAt ℂ (chartTransition (b, p) (b, q)) y :=
    ((ambientAnalyticChart_transition_contDiffOn (b, p) (b, q) 1 y hy).contDiffAt
      (V.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  have hfun : (chartTransition (b, p) (b, q)) ∘ homogeneousChartLift p =ᶠ[𝓝 x] homogeneousChartLift q := by
    filter_upwards [(homogeneousChartLift_domain_open p).mem_nhds hp,
      (homogeneousChartLift_domain_open q).mem_nhds hq] with z hz₁ hz₂
    exact (homogeneousChartLift_sameBase b p q z hz₁ hz₂).2
  have he := hfun.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp x hd (homogeneousChartLift_differentiableAt p x hp)] at he
  exact congrArg (fun f : (ℂ × Fibre) →L[ℂ] AmbientModel => f v) he

theorem homogeneousChartLift_definingFactor_sameBase (b : Bool) (p q : Fin 5) (x : ℂ × Fibre)
    (hp : x.2 p ≠ 0) :
    ambientDefiningFactor (b, p) (b, q) (homogeneousChartLift p x) = ((x.2 q)⁻¹ * x.2 p) ^ 3 := by
  rw [ambientDefiningFactor_sameBase, homogeneousChartLift, ContinuousLinearEquiv.apply_symm_apply,
    normalizedHomogeneousPatch_fibre p x hp]
  simp [Pi.smul_apply, smul_eq_mul, mul_inv_rev]

/-- Agreement of two patch expressions for the same homogeneous numerator. -/
def HomogeneousNumeratorAgrees (b : Bool) (S : Set CompactAmbient) (form : GloballyRepresentedPoleForms 5 2 S) : Prop :=
  ∀ (x : ℂ × Fibre) (p q : Fin 5), x.2 p ≠ 0 → x.2 q ≠ 0 →
    numeratorOnHomogeneousChart b p S form x = numeratorOnHomogeneousChart b q S form x

set_option maxHeartbeats 1600000 in
/-- The actual global double-pole numerator agrees on all projective pivots over either affine base chart. -/
theorem homogeneousNumeratorAgrees (b : Bool) (S : Set CompactAmbient)
    (form : GloballyRepresentedPoleForms 5 2 S) : HomogeneousNumeratorAgrees b S form := by
  intro x p q hp hq
  let v : Fin 4 → Fibre := fun j => Pi.single (p.succAbove j) 1
  let L := Mumford.ProjectiveTopVolume.topVolume x.2 v
  have hL : L ≠ 0 := by
    change Mumford.ProjectiveTopVolume.topVolume x.2 v ≠ 0
    rw [Mumford.ProjectiveTopVolume.topVolume_coordinateTangents_at]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hp
  let xₚ := homogeneousChartLift p x
  let xq := homogeneousChartLift q x
  have h := homogeneousChartLift_sameBase b p q x hp hq
  have he := globalChartTopCoefficient_pullback (b, p) (b, q) 2 S form ⟨xₚ, h.1⟩
    (fun j => fderiv ℂ (homogeneousChartLift p) x (homogeneousVolumeTangents v j))
  change globalChartNumeratorValue (b, q) 5 2 S form _ (chartTransition (b, p) (b, q) xₚ) =
    (ambientDefiningFactor (b, p) (b, q) xₚ) ^ 2 * globalChartNumeratorValue (b, p) 5 2 S form _ xₚ at he
  have hr : (fun j => fderiv ℂ (chartTransition (b, p) (b, q)) xₚ
      (fderiv ℂ (homogeneousChartLift p) x (homogeneousVolumeTangents v j))) =
      fun j => fderiv ℂ (homogeneousChartLift q) x (homogeneousVolumeTangents v j) :=
    funext (fun j => homogeneousChartLift_fderiv_sameBase b p q x hp hq (homogeneousVolumeTangents v j))
  rw [hr, show chartTransition (b, p) (b, q) xₚ = xq from h.2,
    globalChartNumeratorValue_top_of_basis (b, q) 2 S form (normalizedPatchFrame q),
    globalChartNumeratorValue_top_of_basis (b, p) 2 S form (normalizedPatchFrame p),
    determinant_homogeneousChartLift q x v hq, determinant_homogeneousChartLift p x v hp,
    homogeneousChartLift_definingFactor_sameBase b p q x hp] at he
  have ht := congrArg (fun c : ℂ => c * (x.2 q)^6 * L⁻¹) he
  unfold numeratorOnHomogeneousChart
  convert ht.symm using 1 <;> field_simp [hp, hq, hL] <;> ring

def gluedHomogeneousNumerator (b : Bool) (S : Set CompactAmbient) (form : GloballyRepresentedPoleForms 5 2 S)
    (x : ℂ × Fibre) : ℂ := by
  classical
  exact if h : ∃ p, x.2 p ≠ 0 then numeratorOnHomogeneousChart b (Classical.choose h) S form x else 0

theorem gluedHomogeneousNumerator_eq_chart (b : Bool) (S : Set CompactAmbient)
    (form : GloballyRepresentedPoleForms 5 2 S)
    (x : ℂ × Fibre) (p : Fin 5) (hp : x.2 p ≠ 0) :
    gluedHomogeneousNumerator b S form x = numeratorOnHomogeneousChart b p S form x := by
  unfold gluedHomogeneousNumerator
  have hex : ∃ i : Fin 5, x.2 i ≠ 0 := ⟨p, hp⟩
  rw [dite_eq_left hex]
  exact homogeneousNumeratorAgrees b S form x (Classical.choose hex) p (Classical.choose_spec hex) hp

private theorem exists_nonzero_pivot (v : Fibre) (hv : v ≠ 0) : ∃ p, v p ≠ 0 := by
  by_contra! h
  exact hv (funext h)

theorem gluedHomogeneousNumerator_differentiableOn (b : Bool) (S : Set CompactAmbient)
    (form : GloballyRepresentedPoleForms 5 2 S) :
    DifferentiableOn ℂ (gluedHomogeneousNumerator b S form) {x | x.2 ≠ 0} := by
  intro x hx
  obtain ⟨p, hp⟩ := exists_nonzero_pivot x.2 hx
  have hop : IsOpen {y : ℂ × Fibre | y.2 p ≠ 0} :=
    isOpen_ne_fun ((continuous_apply p).comp continuous_snd) continuous_const
  have hd := ((numeratorOnHomogeneousChart_contDiffOn b p S form x hp).contDiffAt
    (hop.mem_nhds hp)).differentiableAt (by simp)
  apply DifferentiableAt.differentiableWithinAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [hop.mem_nhds hp] with y hy
  exact gluedHomogeneousNumerator_eq_chart b S form y p hy

theorem gluedHomogeneousNumerator_smul (b : Bool) (S : Set CompactAmbient)
    (form : GloballyRepresentedPoleForms 5 2 S)
    (h c : ℂ) (v : Fibre) :
    gluedHomogeneousNumerator b S form (h, c • v) = c * gluedHomogeneousNumerator b S form (h, v) := by
  have zeroNumerator : gluedHomogeneousNumerator b S form (h, 0) = 0 := by simp [gluedHomogeneousNumerator]
  by_cases hc : c = 0
  · simp [hc, zeroNumerator]
  by_cases hv : v = 0
  · simp [hv, zeroNumerator]
  obtain ⟨p, hp⟩ := exists_nonzero_pivot v hv
  have hp' : (c • v) p ≠ 0 := mul_ne_zero hc hp
  rw [gluedHomogeneousNumerator_eq_chart b S form (h, c • v) p hp',
    gluedHomogeneousNumerator_eq_chart b S form (h, v) p hp,
    numeratorOnHomogeneousChart_smul b p S form h c v hc]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
/-- The two homogeneous numerator functions have the base transition
of the original double-pole form. -/
theorem gluedHomogeneousNumerator_baseTransition (S : Set CompactAmbient)
    (form : GloballyRepresentedPoleForms 5 2 S) (k : ℂ) (hk : k ≠ 0) (u : Fibre) :
    gluedHomogeneousNumerator true S form (k, u) =
      -k * gluedHomogeneousNumerator false S form (k⁻¹, poleFibreTransition k u) := by
  by_cases hu : u = 0
  · have hz : poleFibreTransition k 0 = 0 := by
      funext i
      fin_cases i <;> simp [poleFibreTransition]
    simp [hu, hz, gluedHomogeneousNumerator]
  let x : ℂ × Fibre := (k, u)
  let y := homogeneousBaseChange x
  obtain ⟨p, hp⟩ := exists_nonzero_pivot u hu
  obtain ⟨q, hq⟩ := exists_nonzero_pivot y.2 (poleFibreTransition_ne_zero k hk u hu)
  let v : Fin 4 → Fibre := fun j => Pi.single (p.succAbove j) 1
  let L := Mumford.ProjectiveTopVolume.topVolume u v
  have hL : L ≠ 0 := by
    change Mumford.ProjectiveTopVolume.topVolume u v ≠ 0
    rw [Mumford.ProjectiveTopVolume.topVolume_coordinateTangents_at]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hp
  let xₚ := homogeneousChartLift p x
  let yq := homogeneousChartLift q y
  let first := fderiv ℂ homogeneousBaseChange x (1, 0)
  let w (j : Fin 4) := poleFibreTransition k (v j)
  have h := homogeneousChartLift_changeBase p q x hk hp hq
  have he := globalChartTopCoefficient_pullback (true, p) (false, q) 2 S form ⟨xₚ, h.1⟩
    (fun j => fderiv ℂ (homogeneousChartLift p) x (homogeneousVolumeTangents v j))
  change globalChartNumeratorValue (false, q) 5 2 S form _ (chartTransition (true, p) (false, q) xₚ) =
    (ambientDefiningFactor (true, p) (false, q) xₚ) ^ 2 *
      globalChartNumeratorValue (true, p) 5 2 S form _ xₚ at he
  have hT : (fun j => fderiv ℂ homogeneousBaseChange x (homogeneousVolumeTangents v j)) =
      homogeneousVolumeTangentsWithBase first w := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · rfl
    · exact homogeneousBaseChange_fderiv_vertical x hk (v i)
  have hr : (fun j => fderiv ℂ (chartTransition (true, p) (false, q)) xₚ
      (fderiv ℂ (homogeneousChartLift p) x (homogeneousVolumeTangents v j))) =
      fun j => fderiv ℂ (homogeneousChartLift q) y (homogeneousVolumeTangentsWithBase first w j) := by
    funext j
    rw [homogeneousChartLift_fderiv_changeBase p q x hk hp hq,
      congrFun hT j]
  have hb : first.1 = -(k⁻¹ ^ 2) := by
    rw [show first.1 = -(x.1)⁻¹ ^ 2 * ((1, 0) : ℂ × Fibre).1 from homogeneousBaseChange_fderiv_first x _ hk]
    simp [x]
  have hv : Mumford.ProjectiveTopVolume.topVolume y.2 w = k * L := poleFibreTransition_topVolume k hk u v
  rw [hr, show chartTransition (true, p) (false, q) xₚ = yq from h.2,
    globalChartNumeratorValue_top_of_basis (false, q) 2 S form (normalizedPatchFrame q),
    globalChartNumeratorValue_top_of_basis (true, p) 2 S form (normalizedPatchFrame p),
    determinant_homogeneousChartLiftWithBase q y first w hq, determinant_homogeneousChartLift p x v hp,
    homogeneousChartLift_definingFactor_changeBase p q x hp, hb, hv] at he
  change gluedHomogeneousNumerator true S form x = -k * gluedHomogeneousNumerator false S form y
  rw [gluedHomogeneousNumerator_eq_chart true S form x p hp, gluedHomogeneousNumerator_eq_chart false S form y q hq]
  have ht := congrArg (fun c : ℂ => c * (y.2 q)^6 * k^2 * L⁻¹) he
  change globalChartNumeratorValue (false, q) 5 2 S form (normalizedPatchFrame q) yq *
      (-k⁻¹ ^ 2 * (-1) ^ (q : ℕ) * (y.2 q)⁻¹ ^ 5 * (k * L)) * (y.2 q)^6 * k^2 * L⁻¹ =
    (((y.2 q)⁻¹ * x.2 p) ^ 3 * k⁻¹) ^ 2 *
      (globalChartNumeratorValue (true, p) 5 2 S form (normalizedPatchFrame p) xₚ *
        ((-1) ^ (p : ℕ) * (x.2 p)⁻¹ ^ 5 * L)) * (y.2 q)^6 * k^2 * L⁻¹ at ht
  unfold numeratorOnHomogeneousChart
  convert ht.symm using 1 <;> field_simp [show x.2 p ≠ 0 from hp, hq, hk, hL] <;> ring

/-- The two actual numerator functions furnish the analytic data used in the polynomial classification. -/
def actualDoublePoleNumeratorCharts (S : Set CompactAmbient) (form : GloballyRepresentedPoleForms 5 2 S) :
    HolomorphicPoleCharts where
  finite := gluedHomogeneousNumerator false S form
  infinity := gluedHomogeneousNumerator true S form
  finite_holomorphic := gluedHomogeneousNumerator_differentiableOn false S form
  infinity_holomorphic := gluedHomogeneousNumerator_differentiableOn true S form
  finite_degreeOne := gluedHomogeneousNumerator_smul false S form
  infinity_degreeOne := gluedHomogeneousNumerator_smul true S form
  transition := fun k hk u => gluedHomogeneousNumerator_baseTransition S form k hk u

private def patchSignLinear (p : Fin 5) : (ProjectivePatchIndex p → ℂ) →L[ℂ] (ProjectivePatchIndex p → ℂ) :=
  ContinuousLinearMap.pi (fun j : ProjectivePatchIndex p =>
    let coefficient : ℂ := Fin.cases 1 (fun k => fibreSignCoefficient p * fibreSignCoefficient k) j.val
    coefficient • (ContinuousLinearMap.proj j : (ProjectivePatchIndex p → ℂ) →L[ℂ] ℂ))

theorem fderiv_modelSign (a : AmbientChartIndex) (x v : AmbientModel) :
    fderiv ℂ (modelSign a) x v = modelSign a v := by
  let L := (modelToPatch a.2).symm.toContinuousLinearMap.comp
    ((patchSignLinear a.2).comp (modelToPatch a.2).toContinuousLinearMap)
  have h : modelSign a = (L : AmbientModel → AmbientModel) := by
    funext y
    change (modelToPatch a.2).symm (patchSign a.2 (modelToPatch a.2 y)) = _
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    congr 1
  rw [h, L.fderiv]

private theorem normalizedPatchFrame_coordinate (p i j : Fin 5) :
    orderedPatchCoordinates p (normalizedPatchFrame p j) i = if j = i then 1 else 0 := by
  change (normalizedPatchFrame p).repr (normalizedPatchFrame p j) i = _
  rw [Module.Basis.repr_self, Finsupp.single_apply]

set_option maxRecDepth 6000 in
theorem determinant_fderiv_modelSign_zero (b : Bool) (x : AmbientModel) :
    (normalizedPatchFrame 0).det (fun i => fderiv ℂ (modelSign (b, 0)) x (normalizedPatchFrame 0 i)) = -1 := by
  let e := normalizedPatchFrame 0
  let d (i : Fin 5) : ℂ := if i = 4 then -1 else 1
  have hm : e.toMatrix (fun i => fderiv ℂ (modelSign (b, 0)) x (e i)) = Matrix.diagonal d := by
    ext i j
    rw [Module.Basis.toMatrix_apply, fderiv_modelSign, Matrix.diagonal_apply]
    change orderedPatchCoordinates 0 (modelSign (b, 0) (e j)) i = _
    have hDiag : Fin.cases (1 : ℂ) (fun k => fibreSignCoefficient 0 * fibreSignCoefficient k)
        (patchCoordinateOrder 0 i).val = d i := by
      fin_cases i
      · change (1 : ℂ) = d 0
        norm_num [d]
      · change fibreSignCoefficient 0 * fibreSignCoefficient 1 = d 1
        norm_num [d, fibreSignCoefficient]
      · change fibreSignCoefficient 0 * fibreSignCoefficient 2 = d 2
        norm_num [d, fibreSignCoefficient]
      · change fibreSignCoefficient 0 * fibreSignCoefficient 3 = d 3
        norm_num [d, fibreSignCoefficient]
      · change fibreSignCoefficient 0 * fibreSignCoefficient 4 = d 4
        norm_num [d, fibreSignCoefficient]
    have ht : orderedPatchCoordinates 0 (modelSign (b, 0) (e j)) i = d i * orderedPatchCoordinates 0 (e j) i := by
      change modelToPatch 0 ((modelToPatch 0).symm (patchSign 0 (modelToPatch 0 (e j)))) (patchCoordinateOrder 0 i) = _
      rw [ContinuousLinearEquiv.apply_symm_apply]
      change (Fin.cases (1 : ℂ) (fun k => fibreSignCoefficient 0 * fibreSignCoefficient k)
        (patchCoordinateOrder 0 i).val) * orderedPatchCoordinates 0 (e j) i = _
      rw [hDiag]
    rw [ht, normalizedPatchFrame_coordinate 0 i j]
    by_cases hi : i = j <;> simp [hi, eq_comm]
  rw [Module.Basis.det_apply, hm, Matrix.det_diagonal, Fin.prod_univ_succ]
  norm_num [d, Fin.prod_univ_succ]

theorem homogeneousChartLift_sign_zero (b : Bool) (h : ℂ) (w : Fibre) :
    modelSign (b, 0) (homogeneousChartLift 0 (h, w)) =
      homogeneousChartLift 0 (h, HolomorphicPoleCharts.coverSign w) := by
  unfold homogeneousChartLift modelSign
  rw [ContinuousLinearEquiv.apply_symm_apply]
  apply congrArg (modelToPatch 0).symm
  funext j
  obtain ⟨j, hj⟩ := j
  refine Fin.cases ?_ (fun i => ?_) j hj
  · intro
    change (1 : ℂ) * h = h
    exact one_mul h
  · intro
    change fibreSignCoefficient 0 * fibreSignCoefficient i * (w i / w 0) =
      HolomorphicPoleCharts.coverSign w i / HolomorphicPoleCharts.coverSign w 0
    fin_cases i <;> simp [fibreSignCoefficient, HolomorphicPoleCharts.coverSign, neg_div]

#print axioms gluedHomogeneousNumerator_differentiableOn
#print axioms gluedHomogeneousNumerator_smul
#print axioms determinant_homogeneousChartLift
#print axioms homogeneousNumeratorAgrees
#print axioms actualDoublePoleNumeratorCharts
#print axioms determinant_fderiv_modelSign_zero

end

end MumfordUpstream.CubicAmbientTopology
