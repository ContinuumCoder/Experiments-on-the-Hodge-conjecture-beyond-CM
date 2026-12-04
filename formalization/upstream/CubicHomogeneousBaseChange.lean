import MumfordUpstream.CubicHomogeneousChart
import MumfordUpstream.CubicChartNumeratorOverlap

/-! # The change between the two homogeneous base charts -/

namespace MumfordUpstream.CubicAmbientTopology

open Mumford.Cubic MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicRelativePurity
open Set Filter
open scoped ContDiff Topology

noncomputable section

def homogeneousBaseChange (x : ℂ × Fibre) : ℂ × Fibre := (x.1⁻¹, poleFibreTransition x.1 x.2)

private theorem poleFibreTransition_eq_fibreChange (k : ℂ) (w : Fibre) :
    poleFibreTransition k w = fibreChange k w := by
  funext j
  fin_cases j <;> simp [poleFibreTransition, fibreChange, div_eq_mul_inv, mul_comm]

theorem poleFibreTransition_ne_zero (k : ℂ) (hk : k ≠ 0) (w : Fibre) (hw : w ≠ 0) :
    poleFibreTransition k w ≠ 0 := by
  rw [poleFibreTransition_eq_fibreChange]
  exact fibreChange_ne_zero ⟨k, hk⟩ ⟨w, hw⟩

private theorem poleFibreTransition_differentiableAt (x : ℂ × Fibre) (hx : x.1 ≠ 0) :
    DifferentiableAt ℂ (fun y : ℂ × Fibre => poleFibreTransition y.1 y.2) x := by
  have h (j : Fin 5) : DifferentiableAt ℂ (fun y : ℂ × Fibre => y.2 j) x :=
    ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℂ ℂ Fibre)).differentiableAt
  have h₁ : DifferentiableAt ℂ (Prod.fst : ℂ × Fibre → ℂ) x :=
    (ContinuousLinearMap.fst ℂ ℂ Fibre).differentiableAt
  have hinv : DifferentiableAt ℂ (fun y : ℂ × Fibre => y.1⁻¹) x := (differentiableAt_inv hx).comp x h₁
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i
  · change DifferentiableAt ℂ (fun y : ℂ × Fibre => y.1 * y.2 0) x
    exact h₁.mul (h 0)
  · exact h 1
  · exact h 2
  · exact h₁.mul (h 3)
  · exact hinv.mul (h 4)

theorem homogeneousBaseChange_differentiableAt (x : ℂ × Fibre) (hx : x.1 ≠ 0) :
    DifferentiableAt ℂ homogeneousBaseChange x := by
  exact ((differentiableAt_inv hx).comp x
    (ContinuousLinearMap.fst ℂ ℂ Fibre).differentiableAt).prodMk (poleFibreTransition_differentiableAt x hx)

private theorem homogeneousBaseChange_fderiv_components (x : ℂ × Fibre) (hx : x.1 ≠ 0) :
    fderiv ℂ homogeneousBaseChange x =
      (fderiv ℂ (fun y : ℂ × Fibre => y.1⁻¹) x).prod
        (fderiv ℂ (fun y : ℂ × Fibre => poleFibreTransition y.1 y.2) x) := by
  have h₁ : DifferentiableAt ℂ (fun y : ℂ × Fibre => y.1⁻¹) x :=
    (differentiableAt_inv hx).comp x (ContinuousLinearMap.fst ℂ ℂ Fibre).differentiableAt
  exact (h₁.hasFDerivAt.prodMk (poleFibreTransition_differentiableAt x hx).hasFDerivAt).fderiv

theorem homogeneousBaseChange_fderiv_first (x v : ℂ × Fibre) (hx : x.1 ≠ 0) :
    (fderiv ℂ homogeneousBaseChange x v).1 = -(x.1)⁻¹ ^ 2 * v.1 := by
  let p := ContinuousLinearMap.fst ℂ ℂ Fibre
  rw [homogeneousBaseChange_fderiv_components x hx]
  change fderiv ℂ (fun y : ℂ × Fibre => (p y)⁻¹) x v = _
  rw [Mumford.fderiv_inverse_apply p.differentiableAt hx, p.fderiv]
  rfl

theorem homogeneousBaseChange_fderiv_vertical (x : ℂ × Fibre) (hx : x.1 ≠ 0) (v : Fibre) :
    fderiv ℂ homogeneousBaseChange x (0, v) = (0, poleFibreTransition x.1 v) := by
  apply Prod.ext
  · rw [homogeneousBaseChange_fderiv_first x _ hx]
    simp
  · let i (w : Fibre) : ℂ × Fibre := (x.1, w)
    have hi : HasFDerivAt i ((0 : Fibre →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ Fibre)) x.2 :=
      (hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id _)
    let G (y : ℂ × Fibre) := poleFibreTransition y.1 y.2
    have hd : DifferentiableAt ℂ G x := poleFibreTransition_differentiableAt x hx
    have h := fderiv_comp x.2 (g := G) (f := i) hd hi.differentiableAt
    rw [hi.fderiv] at h
    have he := congrArg (fun L : Fibre →L[ℂ] Fibre => L v) h
    change fderiv ℂ (poleFibreTransition x.1) x.2 v = fderiv ℂ G x (0, v) at he
    rw [poleFibreTransition_fderiv] at he
    rw [homogeneousBaseChange_fderiv_components x hx]
    exact he.symm

private theorem homogeneousBaseChange_ambientPoint (x : ℂ × FibreNonzero) (hx : x.1 ≠ 0) :
    let y := homogeneousBaseChange (x.1, x.2.val)
    chartInclusion true (x.1, Projectivization.mk' ℂ x.2) =
      chartInclusion false (y.1, Projectivization.mk ℂ y.2 (by
        change poleFibreTransition x.1 x.2.val ≠ 0
        rw [poleFibreTransition_eq_fibreChange]
        exact fibreChange_ne_zero ⟨x.1, hx⟩ x.2)) := by
  let r : OverlapAmbient := (⟨x.1, hx⟩, Projectivization.mk' ℂ x.2)
  let q := overlapTransition r
  have h₀ := ambientOverlapChart_finite q
  have h₁ := ambientOverlapChart_infinity q
  have h := h₁.symm.trans h₀
  change infinityAmbientInclusion ((overlapTransition q).1.val, (overlapTransition q).2) =
    finiteAmbientInclusion (q.1.val, q.2) at h
  rw [show overlapTransition q = r from overlapTransition_involutive r] at h
  change infinityAmbientInclusion (r.1.val, r.2) =
    finiteAmbientInclusion ((overlapTransition r).1.val, (overlapTransition r).2) at h
  have hr := overlapTransition_mk ⟨x.1, hx⟩ x.2
  change overlapTransition r = _ at hr
  rw [hr] at h
  simpa only [r, homogeneousBaseChange, poleFibreTransition_eq_fibreChange, chartInclusion,
    Bool.false_eq_true, if_true, if_false] using h

theorem homogeneousChartLift_changeBase (p q : Fin 5) (x : ℂ × Fibre) (h : x.1 ≠ 0)
    (hp : x.2 p ≠ 0) (hq : (homogeneousBaseChange x).2 q ≠ 0) :
    homogeneousChartLift p x ∈ transitionOpen (true, p) (false, q) ∧
      chartTransition (true, p) (false, q) (homogeneousChartLift p x) = homogeneousChartLift q (homogeneousBaseChange x) := by
  let w : FibreNonzero := ⟨x.2, fun hz => hp (congrFun hz p)⟩
  let y := homogeneousBaseChange x
  let w' : FibreNonzero := ⟨y.2, fun hz => hq (congrFun hz q)⟩
  have he : ambientChartParametrization (true, p) (homogeneousChartLift p x) =
      ambientChartParametrization (false, q) (homogeneousChartLift q y) :=
    (homogeneousChartLift_parametrization (true, p) x.1 w hp).trans
      ((homogeneousBaseChange_ambientPoint (x.1, w) h).trans
        (homogeneousChartLift_parametrization (false, q) y.1 w' hq).symm)
  refine ⟨?_, ?_⟩
  · change homogeneousChartLift p x ∈ ((ambientAnalyticChart (true, p)).symm.trans
        (ambientAnalyticChart (false, q))).source
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, ambientAnalyticChart_target, mem_inter_iff]
    simp only [mem_univ, true_and, mem_preimage]
    rw [ambientAnalyticChart_symm_apply, he, ambientAnalyticChart_source]
    exact mem_range_self _
  · change ((ambientAnalyticChart (true, p)).symm.trans (ambientAnalyticChart (false, q))) (homogeneousChartLift p x) = _
    rw [OpenPartialHomeomorph.trans_apply, ambientAnalyticChart_symm_apply, he,
      ← ambientAnalyticChart_symm_apply (false, q) (homogeneousChartLift q y)]
    apply (ambientAnalyticChart (false, q)).right_inv
    rw [ambientAnalyticChart_target]
    exact mem_univ _

theorem homogeneousChartLift_fderiv_changeBase (p q : Fin 5) (x : ℂ × Fibre) (h : x.1 ≠ 0)
    (hp : x.2 p ≠ 0) (hq : (homogeneousBaseChange x).2 q ≠ 0) (v : ℂ × Fibre) :
    fderiv ℂ (chartTransition (true, p) (false, q)) (homogeneousChartLift p x)
      (fderiv ℂ (homogeneousChartLift p) x v) =
        fderiv ℂ (homogeneousChartLift q) (homogeneousBaseChange x) (fderiv ℂ homogeneousBaseChange x v) := by
  let W := transitionOpen (true, p) (false, q)
  let y := homogeneousChartLift p x
  have hy := (homogeneousChartLift_changeBase p q x h hp hq).1
  have hd : DifferentiableAt ℂ (chartTransition (true, p) (false, q)) y :=
    ((ambientAnalyticChart_transition_contDiffOn (true, p) (false, q) 1 y hy).contDiffAt
      (W.isOpen.mem_nhds hy)).differentiableAt (by norm_num)
  have hq' : ∀ᶠ z in 𝓝 x, (homogeneousBaseChange z).2 q ≠ 0 :=
    (homogeneousBaseChange_differentiableAt x h).continuousAt.tendsto
      ((homogeneousChartLift_domain_open q).mem_nhds hq)
  have hOpen : IsOpen {z : ℂ × Fibre | z.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
  have hfun : (chartTransition (true, p) (false, q)) ∘ homogeneousChartLift p =ᶠ[𝓝 x]
      homogeneousChartLift q ∘ homogeneousBaseChange := by
    filter_upwards [(homogeneousChartLift_domain_open p).mem_nhds hp, hOpen.mem_nhds h, hq'] with z hpz hz hqz
    exact (homogeneousChartLift_changeBase p q z hz hpz hqz).2
  have he := hfun.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp x hd (homogeneousChartLift_differentiableAt p x hp),
    fderiv_comp x (homogeneousChartLift_differentiableAt q _ hq) (homogeneousBaseChange_differentiableAt x h)] at he
  exact congrArg (fun f : (ℂ × Fibre) →L[ℂ] AmbientModel => f v) he

theorem homogeneousChartLift_definingFactor_changeBase (p q : Fin 5) (x : ℂ × Fibre) (hp : x.2 p ≠ 0) :
    ambientDefiningFactor (true, p) (false, q) (homogeneousChartLift p x) =
      (((homogeneousBaseChange x).2 q)⁻¹ * x.2 p) ^ 3 * x.1⁻¹ := by
  rw [ambientDefiningFactor_infinityToFinite, homogeneousChartLift, ContinuousLinearEquiv.apply_symm_apply,
    normalizedHomogeneousPatch_base, normalizedHomogeneousPatch_fibre p x hp]
  have he : fibreChange x.1 ((x.2 p)⁻¹ • x.2) = (x.2 p)⁻¹ • poleFibreTransition x.1 x.2 := by
    funext i
    fin_cases i <;> simp [fibreChange, poleFibreTransition, Pi.smul_apply, smul_eq_mul,
      div_eq_mul_inv, mul_left_comm, mul_comm]
  rw [he]
  simp [homogeneousBaseChange, Pi.smul_apply, smul_eq_mul, mul_inv_rev]

#print axioms homogeneousChartLift_changeBase
#print axioms homogeneousBaseChange_fderiv_vertical
#print axioms homogeneousChartLift_fderiv_changeBase

end

end MumfordUpstream.CubicAmbientTopology
