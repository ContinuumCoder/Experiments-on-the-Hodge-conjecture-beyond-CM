import Mumford.ExteriorPoleDerivative
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.LinearAlgebra.Determinant

/-! The overlap difference of two genuine normal primitives has a
simple pole, and its exterior derivative has a simple pole. The two
local defining equations are allowed to differ by a nonconstant unit. -/

namespace MumfordUpstream.LogarithmicMeridian

open ContinuousAlternatingMap Filter Set
open scoped ContDiff Topology

noncomputable section

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

private theorem topForm_insert_basis {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℂ V) (B : V [⋀^Fin (n + 1)]→L[ℂ] ℂ)
    (i : Fin (n + 1)) (v : V) :
    B (i.insertNth v (i.removeNth b)) = b.equivFun v i * B b := by
  let L := B.toAlternatingMap.toMultilinearMap.toLinearMap b i
  have hL (w : V) : L w = B (Function.update b i w) := rfl
  have hZero (j : Fin (n + 1)) (hji : j ≠ i) : L (b j) = 0 := by
    rw [hL]
    exact B.map_eq_zero_of_eq _ (by rw [Function.update_self, Function.update_of_ne hji]) hji.symm
  have hd : L (b i) = B b := by rw [hL, Function.update_eq_self]
  rw [Fin.insertNth_removeNth, ← hL]
  calc
    L v = L (∑ j, b.equivFun v j • b j) := congrArg L (b.sum_equivFun v).symm
    _ = b.equivFun v i * B b := by
      rw [_root_.map_sum, Finset.sum_eq_single i]
      · rw [map_smul, hd, smul_eq_mul]
      · intro j _ hj
        rw [map_smul, hZero j hj, smul_zero]
      · exact fun h => (h (Finset.mem_univ _)).elim

/-- Leibniz correction for the top form obtained from a contraction.
The normal field may vary, and only its value enters the correction. -/
theorem extDeriv_smul_of_topContraction {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℂ V) {x v : V}
    {f : V → ℂ} (hf : DifferentiableAt ℂ f x)
    {A : V → V [⋀^Fin n]→L[ℂ] ℂ} (hA : DifferentiableAt ℂ A x)
    (B : V [⋀^Fin (n + 1)]→L[ℂ] ℂ) (hB : A x = B.curryLeft v) :
    extDeriv (fun y => f y • A y) x =
      f x • extDeriv A x + fderiv ℂ f x v • B := by
  let D := fderiv ℂ f x
  let E := alternatizeUncurryFinCLM ℂ V ℂ (n := n)
  have hCorrection : E (D.smulRight (B.curryLeft v)) = D v • B := by
    let lhs := E (D.smulRight (B.curryLeft v))
    let rhs := D v • B
    have hEval : lhs b = rhs b := by
      change alternatizeUncurryFin (D.smulRight (B.curryLeft v)) b = rhs b
      rw [alternatizeUncurryFin_apply]
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply,
        curryLeft_apply_apply]
      have hterm (i : Fin (n + 1)) :
          (-1 : ℤ) ^ i.val • (D (b i) • B (Matrix.vecCons v (i.removeNth b))) =
            ((b.equivFun v i) * D (b i)) * B b := by
        rw [smul_comm, ← map_insertNth, topForm_insert_basis]
        simp only [smul_eq_mul]
        ring
      simp_rw [hterm]
      have hD : D v = ∑ i, b.equivFun v i * D (b i) := by
        calc
          _ = D (∑ i, b.equivFun v i • b i) := congrArg D (b.sum_equivFun v).symm
          _ = _ := by simp only [_root_.map_sum, map_smul, smul_eq_mul]
      rw [← Finset.sum_mul, ← hD]
      rfl
    have hAlt : lhs.toAlternatingMap = rhs.toAlternatingMap := by
      rw [AlternatingMap.eq_smul_basis_det b lhs.toAlternatingMap,
        AlternatingMap.eq_smul_basis_det b rhs.toAlternatingMap]
      exact congrArg (fun a : ℂ => a • b.det) hEval
    apply ContinuousAlternatingMap.ext
    intro w
    exact congrArg (fun F : V [⋀^Fin (n + 1)]→ₗ[ℂ] ℂ => F w) hAlt
  change E (fderiv ℂ (fun y => f y • A y) x) =
    f x • E (fderiv ℂ A x) + D v • B
  rw [fderiv_fun_smul hf hA, hB, map_add, map_smul, hCorrection]

/-- On the overlap (q=u f), the scaled second normal minus the
first normal is tangent to the divisor along (f=0). The full
normal derivative exhibits the precise factor of (f). -/
theorem normal_change_derivative {x v w : V} {f q u : V → ℂ}
    (hf : DifferentiableAt ℂ f x) (hu : DifferentiableAt ℂ u x)
    (hq : q =ᶠ[𝓝 x] fun y => u y * f y)
    (hv : fderiv ℂ f x v = 1) (hw : fderiv ℂ q x w = 1) :
    fderiv ℂ f x (u x • w - v) = -(f x * fderiv ℂ u x w) := by
  have hD := hq.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_fun_mul hu hf] at hD
  have he := congrArg (fun D : V →L[ℂ] ℂ => D w) hD
  simp only [hw, _root_.add_apply, _root_.smul_apply, smul_eq_mul] at he
  rw [map_sub, map_smul, hv, smul_eq_mul]
  linear_combination -he

private theorem primitive_difference_pointwise {n : ℕ} {z u : ℂ}
    (hz : z ≠ 0) (hu : u ≠ 0) (B : V [⋀^Fin (n + 1)]→L[ℂ] ℂ) (v w : V) :
    (u * z)⁻¹ • (u^2 • B).curryLeft w - z⁻¹ • B.curryLeft v =
      z⁻¹ • B.curryLeft (u • w - v) := by
  have hs : (u * z)⁻¹ * u^2 = z⁻¹ * u := by
    field_simp
  rw [curryLeft_smul, _root_.smul_apply, map_sub, map_smul, smul_sub, smul_smul, smul_smul, hs]

/-- For the two actual contracted primitives of the double pole, their
difference has the displayed simple-pole numerator. The displayed
formula also gives the extending numerator of its differential.
This is the logarithmic pole criterion on the overlap. -/
theorem normalPrimitiveDifference_extDeriv {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℂ V) {x : V}
    (f q u : V → ℂ) (B : V → V [⋀^Fin (n + 1)]→L[ℂ] ℂ) (v w : V → V)
    (hf : DifferentiableAt ℂ f x) (hu : DifferentiableAt ℂ u x)
    (h₀ : q =ᶠ[𝓝 x] fun y => u y * f y)
    (hf₀ : f x ≠ 0) (hu₀ : u x ≠ 0)
    (hv : fderiv ℂ f x (v x) = 1) (hw : fderiv ℂ q x (w x) = 1)
    (hA : DifferentiableAt ℂ (fun y => (B y).curryLeft (u y • w y - v y)) x) :
    let A := fun y => (B y).curryLeft (u y • w y - v y)
    let β := fun y =>
      (q y)⁻¹ • ((u y)^2 • B y).curryLeft (w y) - (f y)⁻¹ • (B y).curryLeft (v y)
    β x = (f x)⁻¹ • A x ∧
      f x • extDeriv β x = extDeriv A x + fderiv ℂ u x (w x) • B x := by
  dsimp only
  let A := fun y => (B y).curryLeft (u y • w y - v y)
  let β := fun y =>
    (q y)⁻¹ • ((u y)^2 • B y).curryLeft (w y) - (f y)⁻¹ • (B y).curryLeft (v y)
  have hEq : β =ᶠ[𝓝 x] fun y => (f y)⁻¹ • A y := by
    have hfn := hf.continuousAt.eventually_ne hf₀
    have hun := hu.continuousAt.eventually_ne hu₀
    filter_upwards [h₀,hfn,hun] with y hy hyf hyu
    change q y = u y * f y at hy
    change (q y)⁻¹ • ((u y)^2 • B y).curryLeft (w y) - (f y)⁻¹ • (B y).curryLeft (v y) =
      (f y)⁻¹ • (B y).curryLeft (u y • w y - v y)
    rw [hy]
    exact primitive_difference_pointwise hyf hyu (B y) (v y) (w y)
  refine ⟨hEq.self_of_nhds,?_⟩
  change f x • extDeriv β x = _
  let t := u x • w x - v x
  have hT : fderiv ℂ f x t = -(f x * fderiv ℂ u x (w x)) :=
    normal_change_derivative hf hu h₀ hv hw
  have hL : extDeriv (fun y => f y • A y) x =
      f x • extDeriv A x + fderiv ℂ f x t • B x :=
    extDeriv_smul_of_topContraction b hf hA (B x) rfl
  have hCleared : (f x)^2 • extDeriv β x =
      f x • (extDeriv A x + fderiv ℂ u x (w x) • B x) := by
    rw [hEq.extDeriv_eq, Mumford.extDeriv_simplePoleCleared hf hA hf₀, hL, hT]
    let D := extDeriv A x
    let s := fderiv ℂ u x (w x)
    change (2 * f x) • D - (f x • D + (-(f x * s)) • B x) =
      f x • (D + s • B x)
    module
  have hCancel := congrArg (fun v : V [⋀^Fin (n + 1)]→L[ℂ] ℂ => (f x)⁻¹ • v) hCleared
  simpa only [smul_smul, pow_two, inv_mul_cancel₀ hf₀, inv_mul_cancel_left₀ hf₀, one_smul] using hCancel

#print axioms extDeriv_smul_of_topContraction
#print axioms normal_change_derivative
#print axioms normalPrimitiveDifference_extDeriv

/-- Both numerators of the overlap correction extend across the
actual zero locus. The derivative numerator contains the term from
the variation of the transition unit. -/
theorem normalPrimitiveDifference_holomorphicNumerators {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℂ V) {W : Set V} (hW : IsOpen W)
    (f q u : V → ℂ) (B : V → V [⋀^Fin (n + 1)]→L[ℂ] ℂ) (v w : V → V)
    (hf : AnalyticOnNhd ℂ f W) (hu : AnalyticOnNhd ℂ u W)
    (hB : AnalyticOnNhd ℂ B W) (hv : AnalyticOnNhd ℂ v W) (hw : AnalyticOnNhd ℂ w W)
    (h₀ : Set.EqOn q (fun y => u y * f y) W) (hu₀ : ∀ x ∈ W, u x ≠ 0)
    (hv₁ : ∀ x ∈ W, fderiv ℂ f x (v x) = 1)
    (hw₁ : ∀ x ∈ W, fderiv ℂ q x (w x) = 1) :
    let A := fun y => (B y).curryLeft (u y • w y - v y)
    let C := fun y => extDeriv A y + fderiv ℂ u y (w y) • B y
    let β := fun y =>
      (q y)⁻¹ • ((u y)^2 • B y).curryLeft (w y) - (f y)⁻¹ • (B y).curryLeft (v y)
    AnalyticOnNhd ℂ A W ∧ AnalyticOnNhd ℂ C W ∧
      ∀ x ∈ W, f x ≠ 0 → β x = (f x)⁻¹ • A x ∧ f x • extDeriv β x = C x := by
  dsimp only
  let A := fun y => (B y).curryLeft (u y • w y - v y)
  let t := fun y => u y • w y - v y
  let M := V [⋀^Fin n]→L[ℂ] ℂ
  let : NormedAddCommGroup M := inferInstanceAs (NormedAddCommGroup (V [⋀^Fin n]→L[ℂ] ℂ))
  let : NormedSpace ℂ M := inferInstanceAs (NormedSpace ℂ (V [⋀^Fin n]→L[ℂ] ℂ))
  let L := (ContinuousAlternatingMap.curryLeftLI
    (𝕜 := ℂ) (E := V) (F := ℂ) (n := n)).toContinuousLinearMap
  have hA : AnalyticOnNhd ℂ A W := by
    intro x hx
    let ev : V →L[ℂ] (V →L[ℂ] M) →L[ℂ] M := ContinuousLinearMap.apply ℂ M
    have ht : AnalyticAt ℂ t x := ((hu x hx).smul (hw x hx)).sub (hv x hx)
    exact (ev.analyticAt_bilinear (t x,L (B x))).comp₂ ht ((L.analyticAt _).comp (hB x hx))
  refine ⟨hA,?_,?_⟩
  · intro x hx
    let alt := alternatizeUncurryFinCLM ℂ V ℂ (n := n)
    have hD := (alt.analyticAt (fderiv ℂ A x)).comp
      ((hA.fderiv_of_isOpen hW) x hx)
    have hdu : AnalyticAt ℂ (fun y => fderiv ℂ u y (w y)) x := by
      let ev : V →L[ℂ] (V →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ
      exact (ev.analyticAt_bilinear (w x, fderiv ℂ u x)).comp₂ (hw x hx) (hu x hx).fderiv
    exact hD.add (hdu.smul (hB x hx))
  · intro x hx hf₀
    have hEq : q =ᶠ[𝓝 x] fun y => u y * f y := by
      filter_upwards [hW.mem_nhds hx] with y hy
      exact h₀ hy
    exact normalPrimitiveDifference_extDeriv b f q u B v w
      (hf x hx).differentiableAt (hu x hx).differentiableAt hEq hf₀ (hu₀ x hx)
      (hv₁ x hx) (hw₁ x hx) (hA x hx).differentiableAt

#print axioms normalPrimitiveDifference_holomorphicNumerators

/-- The same overlap formula for the scalar coefficients of genuine
holomorphic forms, represented by complex smooth coefficient fields. -/
theorem normalPrimitiveDifference_contDiffNumerators {n : ℕ}
    (b : Module.Basis (Fin (n + 1)) ℂ V) {W : Set V} (hW : IsOpen W)
    (f q u : V → ℂ) (B : V → V [⋀^Fin (n + 1)]→L[ℂ] ℂ) (v w : V → V)
    (hf : ContDiffOn ℂ ∞ f W) (hu : ContDiffOn ℂ ∞ u W) (hB : ContDiffOn ℂ ∞ B W)
    (hv : ContDiffOn ℂ ∞ v W) (hw : ContDiffOn ℂ ∞ w W)
    (h₀ : Set.EqOn q (fun y => u y * f y) W) (hu₀ : ∀ x ∈ W, u x ≠ 0)
    (hv₁ : ∀ x ∈ W, fderiv ℂ f x (v x) = 1)
    (hw₁ : ∀ x ∈ W, fderiv ℂ q x (w x) = 1) :
    let A := fun y => (B y).curryLeft (u y • w y - v y)
    let C := fun y => extDeriv A y + fderiv ℂ u y (w y) • B y
    let β := fun y =>
      (q y)⁻¹ • ((u y)^2 • B y).curryLeft (w y) - (f y)⁻¹ • (B y).curryLeft (v y)
    ContDiffOn ℂ ∞ A W ∧ ContDiffOn ℂ ∞ C W ∧
      ∀ x ∈ W, f x ≠ 0 → β x = (f x)⁻¹ • A x ∧ f x • extDeriv β x = C x := by
  dsimp only
  let A := fun y => (B y).curryLeft (u y • w y - v y)
  let t := fun y => u y • w y - v y
  let L := (ContinuousAlternatingMap.curryLeftLI
    (𝕜 := ℂ) (E := V) (F := ℂ) (n := n)).toContinuousLinearMap
  have ht : ContDiffOn ℂ ∞ t W := (hu.smul hw).sub hv
  have hL : ContDiff ℂ ∞ (fun x : (V [⋀^Fin (n+1)]→L[ℂ] ℂ) × V => L x.1 x.2) :=
    L.isBoundedBilinearMap.contDiff
  have hA : ContDiffOn ℂ ∞ A W := by
    change ContDiffOn ℂ ∞ (fun x => L (B x) (t x)) W
    exact hL.comp_contDiffOn (hB.prodMk ht)
  refine ⟨hA,?_,?_⟩
  · let alt := alternatizeUncurryFinCLM ℂ V ℂ (n := n)
    have hD : ContDiffOn ℂ ∞ (extDeriv A) W :=
      alt.contDiff.comp_contDiffOn (hA.fderiv_of_isOpen hW (by simp))
    have hdu : ContDiffOn ℂ ∞ (fun y => fderiv ℂ u y (w y)) W :=
      (hu.fderiv_of_isOpen hW (by simp)).clm_apply hw
    exact hD.add (hdu.smul hB)
  · intro x hx hf₀
    have hEq : q =ᶠ[𝓝 x] fun y => u y * f y := by
      filter_upwards [hW.mem_nhds hx] with y hy
      exact h₀ hy
    exact normalPrimitiveDifference_extDeriv b f q u B v w
      ((hf.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp))
      ((hu.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp))
      hEq hf₀ (hu₀ x hx) (hv₁ x hx) (hw₁ x hx)
      ((hA.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp))

#print axioms normalPrimitiveDifference_contDiffNumerators

end
end MumfordUpstream.LogarithmicMeridian
