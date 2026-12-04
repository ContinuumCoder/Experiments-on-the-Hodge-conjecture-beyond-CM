import MumfordUpstream.CubicAmbientAnalyticAtlas
import Mumford.CubicHolomorphicVolume
import Mumford.ExteriorPoleDerivative

/-! # Lift from homogeneous coordinates to the actual affine projective charts -/

namespace MumfordUpstream.CubicAmbientTopology

open Mumford.Cubic MumfordUpstream.CubicRelativePurity MumfordUpstream.CubicProjectiveTopology
open Set
open scoped ContDiff

noncomputable section

/-- The coordinates obtained by dividing by a specified nonzero projective coordinate. -/
def normalizedHomogeneousPatch (p : Fin 5) (x : ℂ × Fibre) : ProjectivePatchIndex p → ℂ := fun j =>
  Fin.cases (fun _ => x.1) (fun k _ => x.2 k / x.2 p) j.val j.property

def homogeneousChartLift (p : Fin 5) (x : ℂ × Fibre) : AmbientModel :=
  (modelToPatch p).symm (normalizedHomogeneousPatch p x)

theorem homogeneousChartLift_smul (p : Fin 5) (h c : ℂ) (x : Fibre) (hc : c ≠ 0) :
    homogeneousChartLift p (h, c • x) = homogeneousChartLift p (h, x) := by
  apply congrArg (modelToPatch p).symm
  funext j
  obtain ⟨j, hj⟩ := j
  refine Fin.cases ?_ (fun i => ?_) j hj
  · intro
    rfl
  · intro
    change (c * x i) / (c * x p) = x i / x p
    exact mul_div_mul_left _ _ hc

theorem normalizedHomogeneousPatch_base (p : Fin 5) (x : ℂ × Fibre) :
    normalizedHomogeneousPatch p x (baseCoord p) = x.1 := rfl

theorem normalizedHomogeneousPatch_fibre (p : Fin 5) (x : ℂ × Fibre) (hp : x.2 p ≠ 0) :
    (fibreNormalized p (normalizedHomogeneousPatch p x)).val = (x.2 p)⁻¹ • x.2 := by
  funext j
  by_cases e : j = p
  · subst j
    simp [fibreNormalized, dehomogenizedLift, Pi.smul_apply, smul_eq_mul, hp]
  · simp [fibreNormalized, dehomogenizedLift, e, normalizedHomogeneousPatch, Pi.smul_apply,
      smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem homogeneousChartLift_exists (p : Fin 5) (z : AmbientModel) :
    ∃ x : ℂ × Fibre, x.2 p = 1 ∧ homogeneousChartLift p x = z := by
  let v := modelToPatch p z
  let x : ℂ × Fibre := (v (baseCoord p), (fibreNormalized p v).val)
  have hp : x.2 p = 1 := by simp [x, fibreNormalized, dehomogenizedLift]
  refine ⟨x, hp, ?_⟩
  unfold homogeneousChartLift
  rw [← (modelToPatch p).symm_apply_apply z]
  apply congrArg (modelToPatch p).symm
  funext j
  obtain ⟨j, hj⟩ := j
  refine Fin.cases ?_ (fun i => ?_) j hj
  · intro; rfl
  · intro hi
    change x.2 i / x.2 p = v ⟨i.succ, hi⟩
    rw [hp, div_one]
    have hne : i ≠ p := fun h => hi (congrArg Fin.succ h)
    simp [x, fibreNormalized, dehomogenizedLift, hne]

theorem homogeneousChartLift_parametrization (a : AmbientChartIndex) (h : ℂ) (x : FibreNonzero)
    (hp : x.val a.2 ≠ 0) :
    ambientChartParametrization a (homogeneousChartLift a.2 (h, x.val)) =
      chartInclusion a.1 (h, Projectivization.mk' ℂ x) := by
  unfold ambientChartParametrization homogeneousChartLift
  rw [ContinuousLinearEquiv.apply_symm_apply, projectivePatchMap, normalizedHomogeneousPatch_base]
  apply congrArg (fun u => chartInclusion a.1 (h, u))
  change Projectivization.mk ℂ _ _ = Projectivization.mk ℂ x.val x.property
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  exact ⟨_, (normalizedHomogeneousPatch_fibre a.2 (h, x.val) hp).symm⟩

theorem homogeneousChartLift_equation (a : AmbientChartIndex) (x : ℂ × Fibre) (hp : x.2 a.2 ≠ 0) :
    ambientDefiningFunction a (homogeneousChartLift a.2 x) =
      (x.2 a.2)⁻¹ ^ 3 * homogeneousEquation a.1 x.1 x.2 := by
  unfold ambientDefiningFunction homogeneousChartLift
  rw [ContinuousLinearEquiv.apply_symm_apply, eval_chartPolynomial, normalizedHomogeneousPatch_base,
    normalizedHomogeneousPatch_fibre _ _ hp, homogeneousEquation_smul]

/-- The chart lift is holomorphic on the open set where the pivot is nonzero. -/
theorem homogeneousChartLift_contDiffOn (p : Fin 5) (n : ℕ∞ω) :
    ContDiffOn ℂ n (homogeneousChartLift p) {x | x.2 p ≠ 0} := by
  have hcoord (j : Fin 5) : ContDiff ℂ n (fun x : ℂ × Fibre => x.2 j) := by
    have hj : ContDiff ℂ n (fun x : Fibre => x j) := contDiff_apply ℂ (fun _ : Fin 5 => ℂ) j
    exact hj.comp contDiff_snd
  apply (modelToPatch p).symm.contDiff.comp_contDiffOn
  apply contDiffOn_pi.mpr
  intro j
  obtain ⟨j, hj⟩ := j
  refine Fin.cases ?_ (fun i => ?_) j hj
  · intro
    exact contDiff_fst.contDiffOn
  · intro
    exact (hcoord i).contDiffOn.div (hcoord p).contDiffOn (fun _ hx => hx)

theorem homogeneousChartLift_domain_open (p : Fin 5) : IsOpen {y : ℂ × Fibre | y.2 p ≠ 0} :=
  isOpen_ne_fun ((continuous_apply p).comp continuous_snd) continuous_const

theorem homogeneousChartLift_differentiableAt (p : Fin 5) (x : ℂ × Fibre) (hp : x.2 p ≠ 0) :
    DifferentiableAt ℂ (homogeneousChartLift p) x :=
  ((homogeneousChartLift_contDiffOn p 1 x hp).contDiffAt
    ((homogeneousChartLift_domain_open p).mem_nhds hp)).differentiableAt (by norm_num)

def normalizeFibre (p : Fin 5) (x : ℂ × Fibre) : Fibre := (x.2 p)⁻¹ • x.2

/-- The derivative of the actual fibre normalization has the radial correction
which drops out of the homogeneous volume. -/
theorem fderiv_normalizeFibre (p : Fin 5) (x v : ℂ × Fibre) (hp : x.2 p ≠ 0) :
    fderiv ℂ (normalizeFibre p) x v = (x.2 p)⁻¹ • v.2 + (-(x.2 p)⁻¹ ^ 2 * v.2 p) • x.2 := by
  let pr : (ℂ × Fibre) →L[ℂ] Fibre := ContinuousLinearMap.snd ℂ ℂ Fibre
  let l : (ℂ × Fibre) →L[ℂ] ℂ := (ContinuousLinearMap.proj p).comp pr
  have hl : DifferentiableAt ℂ (fun y : ℂ × Fibre => y.2 p) x := l.differentiableAt
  have hInv : DifferentiableAt ℂ (fun y : ℂ × Fibre => (y.2 p)⁻¹) x := (differentiableAt_inv hp).comp x hl
  change fderiv ℂ (fun y : ℂ × Fibre => (y.2 p)⁻¹ • pr y) x v = _
  rw [fderiv_fun_smul hInv pr.differentiableAt]
  simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.smulRight_apply,
    Mumford.fderiv_inverse_apply hl hp]
  change (x.2 p)⁻¹ • fderiv ℂ pr x v + (-(x.2 p)⁻¹ ^ 2 * fderiv ℂ l x v) • x.2 = _
  rw [pr.fderiv, l.fderiv]
  rfl

def patchCoordinateExtraction (p : Fin 5) : (ℂ × Fibre) →L[ℂ] (ProjectivePatchIndex p → ℂ) :=
  ContinuousLinearMap.pi (fun j => Fin.cases (fun _ => ContinuousLinearMap.fst ℂ ℂ Fibre)
    (fun i _ => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ ℂ Fibre)) j.val j.property)

private theorem normalizedHomogeneousPatch_eq_extraction (p : Fin 5) :
    normalizedHomogeneousPatch p = fun x => patchCoordinateExtraction p (x.1, normalizeFibre p x) := by
  funext x j
  obtain ⟨j, hj⟩ := j
  refine Fin.cases ?_ (fun i => ?_) j hj
  · intro
    rfl
  · intro
    change x.2 i / x.2 p = (x.2 p)⁻¹ * x.2 i
    rw [div_eq_mul_inv, mul_comm]

theorem fderiv_homogeneousChartLift (p : Fin 5) (x v : ℂ × Fibre) (hp : x.2 p ≠ 0) :
    fderiv ℂ (homogeneousChartLift p) x v =
      (modelToPatch p).symm (patchCoordinateExtraction p (v.1, fderiv ℂ (normalizeFibre p) x v)) := by
  let pr : (ℂ × Fibre) →L[ℂ] Fibre := ContinuousLinearMap.snd ℂ ℂ Fibre
  let l : (ℂ × Fibre) →L[ℂ] ℂ := (ContinuousLinearMap.proj p).comp pr
  have hInv : DifferentiableAt ℂ (fun y : ℂ × Fibre => (y.2 p)⁻¹) x :=
    (differentiableAt_inv hp).comp x l.differentiableAt
  have hn : DifferentiableAt ℂ (normalizeFibre p) x := hInv.smul pr.differentiableAt
  have hN := (ContinuousLinearMap.fst ℂ ℂ Fibre).hasFDerivAt.prodMk hn.hasFDerivAt
  let L := (modelToPatch p).symm.toContinuousLinearMap.comp (patchCoordinateExtraction p)
  have hComp := L.hasFDerivAt.comp x hN
  have hEq : homogeneousChartLift p = L ∘ (fun y : ℂ × Fibre =>
      ((ContinuousLinearMap.fst ℂ ℂ Fibre) y, normalizeFibre p y)) := by
    funext y
    exact congrArg (modelToPatch p).symm (congrFun (normalizedHomogeneousPatch_eq_extraction p) y)
  rw [hEq, hComp.fderiv]
  rfl

#print axioms homogeneousChartLift_parametrization
#print axioms homogeneousChartLift_equation
#print axioms homogeneousChartLift_contDiffOn
#print axioms fderiv_normalizeFibre
#print axioms fderiv_homogeneousChartLift

end

end MumfordUpstream.CubicAmbientTopology
