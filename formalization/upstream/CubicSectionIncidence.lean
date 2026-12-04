import MumfordUpstream.CubicMovingAmbientChart

/-! Polynomial coordinate tests for membership in either of the two
sections of the actual compact cubic family. -/

namespace MumfordUpstream.CubicAmbientTopology

open Filter MvPolynomial Topology Set
open Mumford.Cubic Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicRelativePurity

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem projective_mk_eq_iff_anchored (v w : FibreNonzero) (hw : w.val 0 ≠ 0) :
    Projectivization.mk' ℂ v = Projectivization.mk' ℂ w ↔
      ∀ i, w.val 0 * v.val i = v.val 0 * w.val i := by
  constructor
  · intro h
    obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ v.property w.property).mp h
    have hc' : v.val = c • w.val := hc.symm
    intro i
    rw [hc']
    simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul]
    ring
  · intro h
    have he : v.val = (v.val 0 / w.val 0) • w.val := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff hw).mpr
      rw [mul_comm (v.val i), h]
    have hne : v.val 0 / w.val 0 ≠ 0 := by
      intro hn
      apply v.property
      rw [he,hn,zero_smul]
    apply (Projectivization.mk_eq_mk_iff ℂ _ _ v.property w.property).mpr
    exact ⟨Units.mk0 _ hne,he.symm⟩

/-- Finite affine base coordinate of the two distinguished sections. -/
def sectionBase (root : ℂ) (j : Fin 2) : ℂ := if j = 0 then 0 else root

/-- The finite fibre coordinates have first coordinate one. -/
def sectionFibre (j : Fin 2) : FibreNonzero :=
  ⟨if j = 0 then ![1,0,0,0,0] else ![1,0,-1,1,0], by
    intro h
    have h₀ := congrFun h (0 : Fin 5)
    fin_cases j <;> norm_num at h₀⟩

@[simp] theorem sectionFibre_zero (j : Fin 2) : (sectionFibre j).val 0 = 1 := by
  fin_cases j <;> rfl

theorem movingSectionAmbientPoint_eq_chartInclusion (P : PlaneRows ℂ) (lambdaValue : ℂ) (j : Fin 2) :
    movingSectionAmbientPoint P lambdaValue j =
      finiteAmbientInclusion (sectionBase (framedSecondSectionRoot P lambdaValue) j,
        Projectivization.mk' ℂ (sectionFibre j)) := by
  let u := actualFramedCenter P lambdaValue j
  have he : (modelToPatch 0) (movingSectionChart P lambdaValue j 0) = witnessToFinitePatch u := by
    change (modelToPatch 0) ((modelToPatch 0).symm (witnessToFinitePatch (u + 0))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply, add_zero]
  change projectivePatchMap false 0 ((modelToPatch 0) (movingSectionChart P lambdaValue j 0)) = _
  rw [he]
  unfold projectivePatchMap
  apply congrArg finiteAmbientInclusion
  refine Prod.ext ?_ ?_
  · change u 0 = _
    fin_cases j <;> rfl
  · apply congrArg (Projectivization.mk' ℂ)
    apply Subtype.ext
    funext i
    change dehomogenizedLift 0 (witnessToFinitePatch u) i.succ = _
    rw [witness_dehomogenizedLift]
    fin_cases i <;> fin_cases j <;> rfl

/-- Over the finite base chart the fibre condition is given by the five
minors using the first coordinate of the section. -/
theorem finiteAmbientInclusion_eq_section_iff (root h : ℂ) (j : Fin 2) (v : FibreNonzero) :
    finiteAmbientInclusion (h, Projectivization.mk' ℂ v) =
      finiteAmbientInclusion (sectionBase root j, Projectivization.mk' ℂ (sectionFibre j)) ↔
    h = sectionBase root j ∧ ∀ i, v.val i = v.val 0 * (sectionFibre j).val i := by
  rw [finiteAmbientInclusion_injective.eq_iff]
  rw [Prod.mk.injEq, projective_mk_eq_iff_anchored _ _ (by simp)]
  simp

/-- An infinity-chart point represents a section precisely when its base
coordinate is reciprocal and its homogeneous fibre agrees after the
specified bundle transition. -/
theorem infinityAmbientInclusion_eq_section_iff (root k : ℂ) (j : Fin 2) (v : FibreNonzero) :
    infinityAmbientInclusion (k, Projectivization.mk' ℂ v) =
      finiteAmbientInclusion (sectionBase root j, Projectivization.mk' ℂ (sectionFibre j)) ↔
    k * sectionBase root j = 1 ∧ ∀ i, sectionBase root j * v.val i =
      v.val 0 * fibreChange (sectionBase root j) (sectionFibre j).val i := by
  let h := sectionBase root j
  have hFirst : fibreChange h (sectionFibre j).val 0 = h := by simp [fibreChange]
  constructor
  · intro he
    obtain ⟨r, hr, hs⟩ := ambientOverlap_of_eq he.symm
    have hr₀ : r.1.val = h := congrArg Prod.fst hr
    let hₙ : NonzeroBase := ⟨h, hr₀ ▸ r.1.property⟩
    let w : FibreNonzero := ⟨fibreChange h (sectionFibre j).val, fibreChange_ne_zero hₙ (sectionFibre j)⟩
    have hr₁ : r = (hₙ, Projectivization.mk' ℂ (sectionFibre j)) :=
      Prod.ext (Subtype.ext hr₀) (congrArg (fun p : Ambient => p.2) hr)
    rw [hr₁, overlapTransition_mk] at hs
    have hk : k = h⁻¹ := (congrArg Prod.fst hs).symm
    have hw : Projectivization.mk' ℂ v = Projectivization.mk' ℂ w := (congrArg Prod.snd hs).symm
    have hh : w.val 0 ≠ 0 := by
      change fibreChange h (sectionFibre j).val 0 ≠ 0
      rw [hFirst]
      exact hₙ.property
    have hV := (projective_mk_eq_iff_anchored v w hh).mp hw
    refine ⟨by rw [hk]; exact inv_mul_cancel₀ hₙ.property, ?_⟩
    simpa only [w,hFirst] using hV
  · rintro ⟨hk,hv⟩
    have h₀ : h ≠ 0 := by
      intro hn
      change k * h = 1 at hk
      rw [hn,mul_zero] at hk
      exact zero_ne_one hk
    let hₙ : NonzeroBase := ⟨h,h₀⟩
    let w : FibreNonzero := ⟨fibreChange h (sectionFibre j).val, fibreChange_ne_zero hₙ (sectionFibre j)⟩
    have hw : w.val 0 ≠ 0 := by change fibreChange h (sectionFibre j).val 0 ≠ 0; rwa [hFirst]
    have hV : Projectivization.mk' ℂ v = Projectivization.mk' ℂ w :=
      (projective_mk_eq_iff_anchored v w hw).mpr (by simpa only [w,hFirst] using hv)
    have hK : k = h⁻¹ := by
      have hk' : k = 1 / h := (eq_div_iff h₀).mpr hk
      simpa only [one_div] using hk'
    let r : OverlapAmbient := (hₙ,Projectivization.mk' ℂ (sectionFibre j))
    have hr := (ambientOverlapChart_finite r).symm.trans (ambientOverlapChart_infinity r)
    change finiteAmbientInclusion (h, Projectivization.mk' ℂ (sectionFibre j)) =
      infinityAmbientInclusion ((overlapTransition r).1.val,(overlapTransition r).2) at hr
    dsimp only [r] at hr
    rw [overlapTransition_mk] at hr
    rw [hK,hV]
    exact hr.symm

#print axioms movingSectionAmbientPoint_eq_chartInclusion
#print axioms infinityAmbientInclusion_eq_section_iff

end

end MumfordUpstream.CubicAmbientTopology
