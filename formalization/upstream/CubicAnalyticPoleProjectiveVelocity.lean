import MumfordUpstream.CubicHomogeneousNumerator
import MumfordUpstream.CubicAnalyticPoleVolumeCoefficients

/-! # Projective velocity and the Jacobian of the affine chart transition -/

namespace MumfordUpstream.CubicAmbientTopology

open Mumford.Cubic MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicRelativePurity
open Set TopologicalSpace
open scoped ContDiff

noncomputable section

set_option maxRecDepth 8192

def affineVelocity (p : Fin 5) (v : AmbientModel) : ℂ × Fibre :=
  let w := modelToPatch p v
  (w (baseCoord p), fun j => if h : j = p then 0 else w ⟨j.succ, fun e => h (Fin.succ_injective _ e)⟩)

theorem affineVelocity_at_pivot (p : Fin 5) (v : AmbientModel) : (affineVelocity p v).2 p = 0 := by
  simp [affineVelocity]

private theorem affineVelocity_smul (p : Fin 5) (c : ℂ) (v : AmbientModel) :
    affineVelocity p (c • v) = (c * (affineVelocity p v).1, c • (affineVelocity p v).2) := by
  refine Prod.ext ?_ ?_
  · simp [affineVelocity, Pi.smul_apply, smul_eq_mul]
  · funext j
    by_cases h : j = p <;> simp [affineVelocity, h, Pi.smul_apply, smul_eq_mul]

theorem patchCoordinateExtraction_affineVelocity (p : Fin 5) (v : AmbientModel) :
    patchCoordinateExtraction p (affineVelocity p v) = modelToPatch p v := by
  funext j
  obtain ⟨j, hj⟩ := j
  refine Fin.cases ?_ (fun i => ?_) j hj
  · intro
    rfl
  · intro hi
    have hne : i ≠ p := fun e => hi (congrArg Fin.succ e)
    change (affineVelocity p v).2 i = modelToPatch p v ⟨i.succ, hi⟩
    simp only [affineVelocity, hne, dite_false]

/-- The homogeneous representative of an affine tangent vector splits
the derivative of the projective normalization at any nonzero pivot. -/
theorem fderiv_chartLift_affineVelocity (p : Fin 5) (x : ℂ × Fibre) (v : AmbientModel) (hp : x.2 p ≠ 0) :
    fderiv ℂ (homogeneousChartLift p) x ((affineVelocity p v).1, x.2 p • (affineVelocity p v).2) = v := by
  have hz : (x.2 p • (affineVelocity p v).2 : Fibre) p = 0 := by
    simp only [Pi.smul_apply, affineVelocity_at_pivot, smul_zero]
  rw [fderiv_homogeneousChartLift p x _ hp, fderiv_normalizeFibre p x _ hp]
  have he : (x.2 p)⁻¹ • (x.2 p • (affineVelocity p v).2) +
      (-(x.2 p)⁻¹ ^ 2 * (x.2 p • (affineVelocity p v).2 : Fibre) p) • x.2 =
      (affineVelocity p v).2 := by
    rw [hz, mul_zero, zero_smul, add_zero, smul_smul, inv_mul_cancel₀ hp, one_smul]
  rw [he, patchCoordinateExtraction_affineVelocity, ContinuousLinearEquiv.symm_apply_apply]

private theorem affineVelocity_after_chartLift (p : Fin 5) (x u : ℂ × Fibre) (hp : x.2 p ≠ 0) :
    affineVelocity p (fderiv ℂ (homogeneousChartLift p) x u) = (u.1, fderiv ℂ (normalizeFibre p) x u) := by
  rw [fderiv_homogeneousChartLift p x _ hp]
  refine Prod.ext ?_ ?_
  · change (modelToPatch p) ((modelToPatch p).symm _) (baseCoord p) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  · funext j
    by_cases hj : j = p
    · subst j
      rw [affineVelocity_at_pivot, fderiv_normalizeFibre p x u hp]
      change 0 = (x.2 p)⁻¹ * u.2 p + (-(x.2 p)⁻¹ ^ 2 * u.2 p) * x.2 p
      field_simp [hp] <;> ring
    · simp only [affineVelocity, hj, dite_false, ContinuousLinearEquiv.apply_symm_apply]
      rfl

/-- The derivative of the affine chart change preserves the base velocity
and has the projective radial correction in the fibre velocity. -/
theorem affineVelocity_chartTransition (b : Bool) (p q : Fin 5) (x : ℂ × Fibre) (v : AmbientModel)
    (hp : x.2 p ≠ 0) (hq : x.2 q ≠ 0) :
    affineVelocity q (fderiv ℂ (chartTransition (b, p) (b, q)) (homogeneousChartLift p x) v) =
      ((affineVelocity p v).1,
        ((x.2 q)⁻¹ * x.2 p) • (affineVelocity p v).2 +
          (-(x.2 q)⁻¹ ^ 2 * (x.2 p * (affineVelocity p v).2 q)) • x.2) := by
  let u : ℂ × Fibre := ((affineVelocity p v).1, x.2 p • (affineVelocity p v).2)
  have he := homogeneousChartLift_fderiv_sameBase b p q x hp hq u
  rw [show fderiv ℂ (homogeneousChartLift p) x u = v from fderiv_chartLift_affineVelocity p x v hp] at he
  rw [he, affineVelocity_after_chartLift q x u hq, fderiv_normalizeFibre q x u hq]
  simp only [u, smul_smul, Pi.smul_apply, smul_eq_mul]

def chartTransitionDerivativeEquiv (b : Bool) (p q : Fin 5) (x : ℂ × Fibre)
    (hp : x.2 p ≠ 0) (hq : x.2 q ≠ 0) : AmbientModel ≃ₗ[ℂ] AmbientModel :=
  LinearEquiv.ofLinearMap
    (fderiv ℂ (chartTransition (b, p) (b, q)) (homogeneousChartLift p x)).toLinearMap
    (fderiv ℂ (chartTransition (b, q) (b, p)) (homogeneousChartLift q x)).toLinearMap
    (by
      apply LinearMap.ext
      intro v
      let u : ℂ × Fibre := ((affineVelocity q v).1, x.2 q • (affineVelocity q v).2)
      change fderiv ℂ (chartTransition (b, p) (b, q)) (homogeneousChartLift p x)
        (fderiv ℂ (chartTransition (b, q) (b, p)) (homogeneousChartLift q x) v) = v
      nth_rw 1 [← fderiv_chartLift_affineVelocity q x v hq]
      rw [show fderiv ℂ (homogeneousChartLift q) x ((affineVelocity q v).1, x.2 q • (affineVelocity q v).2) =
        fderiv ℂ (homogeneousChartLift q) x u from rfl,
        homogeneousChartLift_fderiv_sameBase b q p x hq hp u,
        homogeneousChartLift_fderiv_sameBase b p q x hp hq u]
      exact fderiv_chartLift_affineVelocity q x v hq)
    (by
      apply LinearMap.ext
      intro v
      let u : ℂ × Fibre := ((affineVelocity p v).1, x.2 p • (affineVelocity p v).2)
      change fderiv ℂ (chartTransition (b, q) (b, p)) (homogeneousChartLift q x)
        (fderiv ℂ (chartTransition (b, p) (b, q)) (homogeneousChartLift p x) v) = v
      nth_rw 1 [← fderiv_chartLift_affineVelocity p x v hp]
      rw [show fderiv ℂ (homogeneousChartLift p) x ((affineVelocity p v).1, x.2 p • (affineVelocity p v).2) =
        fderiv ℂ (homogeneousChartLift p) x u from rfl,
        homogeneousChartLift_fderiv_sameBase b p q x hp hq u,
        homogeneousChartLift_fderiv_sameBase b q p x hq hp u]
      exact fderiv_chartLift_affineVelocity p x v hp)

theorem chartTransitionDerivativeEquiv_apply (b : Bool) (p q : Fin 5) (x : ℂ × Fibre)
    (hp : x.2 p ≠ 0) (hq : x.2 q ≠ 0) (v : AmbientModel) :
    chartTransitionDerivativeEquiv b p q x hp hq v =
      fderiv ℂ (chartTransition (b, p) (b, q)) (homogeneousChartLift p x) v := rfl

private theorem determinant_on_mapped_tangents
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (e : Module.Basis (Fin 5) ℂ V) (f : Module.Basis (Fin 5) ℂ W)
    (T : V →ₗ[ℂ] W) (a : Fin 5 → V) :
    f.det (fun j => T (a j)) = f.det (fun j => T (e j)) * e.det a := by
  let form : V [⋀^Fin 5]→ₗ[ℂ] ℂ := f.det.compLinearMap T
  have hh := congrArg (fun vol : V [⋀^Fin 5]→ₗ[ℂ] ℂ => vol a)
    (form.eq_smul_basis_det e)
  exact hh

set_option maxHeartbeats 1300000 in
theorem chartTransitionDerivativeEquiv_det (b : Bool) (p q : Fin 5) (x : ℂ × Fibre)
    (hp : x.2 p ≠ 0) (hq : x.2 q ≠ 0) :
    (normalizedPatchFrame q).det
      (fun i => chartTransitionDerivativeEquiv b p q x hp hq (normalizedPatchFrame p i)) =
      (-1 : ℂ) ^ p.val * (-1 : ℂ) ^ q.val * ((x.2 q)⁻¹ * x.2 p) ^ 5 := by
  let e := normalizedPatchFrame p
  let f := normalizedPatchFrame q
  let T := chartTransitionDerivativeEquiv b p q x hp hq
  let m := f.det (fun i => T (e i))
  let w : Fin 4 → Fibre := fun j => Pi.single (p.succAbove j) 1
  let L := Mumford.ProjectiveTopVolume.topVolume x.2 w
  have hL : L ≠ 0 := by
    change Mumford.ProjectiveTopVolume.topVolume x.2 w ≠ 0
    rw [Mumford.ProjectiveTopVolume.topVolume_coordinateTangents_at]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hp
  let ap (j : Fin 5) := fderiv ℂ (homogeneousChartLift p) x (homogeneousVolumeTangents w j)
  let aq (j : Fin 5) := fderiv ℂ (homogeneousChartLift q) x (homogeneousVolumeTangents w j)
  have hT : (fun j => T (ap j)) = aq := by
    funext j
    exact homogeneousChartLift_fderiv_sameBase b p q x hp hq (homogeneousVolumeTangents w j)
  have he : f.det (fun j => T (ap j)) = m * e.det ap :=
    determinant_on_mapped_tangents e f T.toLinearMap ap
  rw [hT, show f.det aq = (-1 : ℂ) ^ q.val * (x.2 q)⁻¹ ^ 5 * L from
      determinant_homogeneousChartLift q x w hq,
    show e.det ap = (-1 : ℂ) ^ p.val * (x.2 p)⁻¹ ^ 5 * L from
      determinant_homogeneousChartLift p x w hp] at he
  have hs : (-1 : ℂ) ^ p.val * (-1 : ℂ) ^ p.val = 1 := by fin_cases p <;> norm_num
  change m = _
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (pow_ne_zero _ (inv_ne_zero hp))) hL)
  rw [← he, mul_pow]
  have hpow : (x.2 p) ^ 5 * (x.2 p)⁻¹ ^ 5 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hp, one_pow]
  calc
    _ = (((-1 : ℂ) ^ p.val * (-1 : ℂ) ^ p.val) *
        ((x.2 p) ^ 5 * (x.2 p)⁻¹ ^ 5)) * ((-1 : ℂ) ^ q.val * (x.2 q)⁻¹ ^ 5 * L) := by
          simp only [hs, hpow, one_mul]
    _ = _ := by ring

def simplePoleBaseCoefficient (p : Fin 5) (x : ℂ × Fibre) (v : AmbientModel) : ℂ :=
  (-1 : ℂ) ^ p.val * (x.2 p)⁻¹ ^ 2 * (affineVelocity p v).1

def simplePoleFibreCoefficient (p : Fin 5) (x : ℂ × Fibre) (v : AmbientModel) : Fibre :=
  ((-1 : ℂ) ^ p.val * (x.2 p)⁻¹) • (affineVelocity p v).2

set_option maxHeartbeats 1500000 in
/-- In the volume-dual coordinates of the simple-pole term, the base
coefficient agrees on the overlap and the fibre coefficients differ by
the radial Euler vector. -/
theorem simplePoleVelocity_overlap (b : Bool) (p q : Fin 5) (x : ℂ × Fibre)
    (hp : x.2 p ≠ 0) (hq : x.2 q ≠ 0) (v w : AmbientModel)
    (h : w = (ambientDefiningFactor (b, p) (b, q) (homogeneousChartLift p x) /
        (normalizedPatchFrame q).det
          (fun j => chartTransitionDerivativeEquiv b p q x hp hq (normalizedPatchFrame p j))) •
      chartTransitionDerivativeEquiv b p q x hp hq v) :
    simplePoleBaseCoefficient q x w = simplePoleBaseCoefficient p x v ∧
      simplePoleFibreCoefficient q x w =
        simplePoleFibreCoefficient p x v - ((simplePoleFibreCoefficient p x v q) / x.2 q) • x.2 := by
  let σ (i : Fin 5) : ℂ := (-1 : ℂ) ^ i.val
  have hs (i : Fin 5) : σ i * σ i = 1 := by fin_cases i <;> norm_num [σ]
  let c : ℂ := σ p * σ q * ((x.2 p)⁻¹ * x.2 q) ^ 2
  have hc : ambientDefiningFactor (b, p) (b, q) (homogeneousChartLift p x) /
      (normalizedPatchFrame q).det
        (fun j => chartTransitionDerivativeEquiv b p q x hp hq (normalizedPatchFrame p j)) = c := by
    rw [homogeneousChartLift_definingFactor_sameBase b p q x hp,
      chartTransitionDerivativeEquiv_det b p q x hp hq]
    change ((x.2 q)⁻¹ * x.2 p) ^ 3 /
      (σ p * σ q * ((x.2 q)⁻¹ * x.2 p) ^ 5) = c
    have hm : σ p * σ q ≠ 0 := mul_ne_zero
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    rw [div_eq_iff (mul_ne_zero hm (pow_ne_zero _ (mul_ne_zero (inv_ne_zero hq) hp)))]
    have hm₂ : (σ p * σ q) * (σ p * σ q) = 1 := by
      rw [mul_mul_mul_comm, hs p, hs q, one_mul]
    calc
      _ = 1 * (((x.2 p)⁻¹ * x.2 q) ^ 2 * ((x.2 q)⁻¹ * x.2 p) ^ 5) := by
        rw [one_mul]
        field_simp [hp, hq]
      _ = _ := by
        rw [← hm₂]
        dsimp only [c]
        ring
  rw [h, hc]
  unfold simplePoleBaseCoefficient simplePoleFibreCoefficient
  rw [affineVelocity_smul, chartTransitionDerivativeEquiv_apply,
    affineVelocity_chartTransition b p q x v hp hq]
  constructor
  · change σ q * (x.2 q)⁻¹ ^ 2 * (c * (affineVelocity p v).1) =
      σ p * (x.2 p)⁻¹ ^ 2 * (affineVelocity p v).1
    have hr : σ q * (x.2 q)⁻¹ ^ 2 * c = σ p * (x.2 p)⁻¹ ^ 2 := by
      dsimp only [c]
      calc
        _ = σ p * (σ q * σ q) * ((x.2 q)⁻¹ ^ 2 * ((x.2 p)⁻¹ * x.2 q) ^ 2) := by ring
        _ = _ := by rw [hs q, mul_one]; field_simp [hp, hq]
    rw [← mul_assoc, hr]
  · funext j
    change σ q * (x.2 q)⁻¹ * (c * (((x.2 q)⁻¹ * x.2 p) * (affineVelocity p v).2 j +
      (-(x.2 q)⁻¹ ^ 2 * (x.2 p * (affineVelocity p v).2 q)) * x.2 j)) =
      σ p * (x.2 p)⁻¹ * (affineVelocity p v).2 j -
        (σ p * (x.2 p)⁻¹ * (affineVelocity p v).2 q / x.2 q) * x.2 j
    have hr : σ q * (x.2 q)⁻¹ * c = σ p * ((x.2 p)⁻¹ ^ 2 * x.2 q) := by
      dsimp only [c]
      calc
        _ = σ p * (σ q * σ q) * ((x.2 q)⁻¹ * ((x.2 p)⁻¹ * x.2 q) ^ 2) := by ring
        _ = _ := by rw [hs q, mul_one]; field_simp [hp, hq]
    rw [← mul_assoc, hr]
    field_simp [hp, hq] <;> ring

#print axioms affineVelocity_chartTransition
#print axioms chartTransitionDerivativeEquiv_det
#print axioms simplePoleVelocity_overlap

end

end MumfordUpstream.CubicAmbientTopology
