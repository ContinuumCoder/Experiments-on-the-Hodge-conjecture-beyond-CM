import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.Basic

/-! Component formulas for the exterior differential in a product
chart, with the normal covector in the first wedge position. -/

namespace MumfordUpstream.LogarithmicMeridian

open ContinuousAlternatingMap

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private abbrev V (E : Type) := E × ℂ
private abbrev horizontal : E →L[ℂ] V E := ContinuousLinearMap.inl ℂ E ℂ
private abbrev vertical : V E := (0,1)

theorem normalChart_horizontalSlice_hasFDerivAt (w : ℂ) (x : E) :
    HasFDerivAt (fun y : E => (y,w)) (horizontal (E := E)) x := by
  have hL : HasFDerivAt (horizontal (E := E)) (horizontal (E := E)) x :=
    ContinuousLinearMap.hasFDerivAt _
  convert hL.add_const ((0,w) : V E) using 1
  funext y
  simp [horizontal]

/-- The purely tangential coefficient of an ambient form. -/
def ambientTangentialCoefficient {n : ℕ} (A : V E [⋀^Fin n]→L[ℂ] ℂ) : E [⋀^Fin n]→L[ℂ] ℂ :=
  A.compContinuousLinearMap horizontal

/-- The coefficient of the ordinary normal differential, taken with
the normal vector first. -/
def ambientNormalCoefficient {n : ℕ} (A : V E [⋀^Fin (n + 1)]→L[ℂ] ℂ) :
    E [⋀^Fin n]→L[ℂ] ℂ :=
  (A.curryLeft vertical).compContinuousLinearMap horizontal

/-- Extend a tangential coefficient as an ambient form with zero
normal coefficient by precomposing each vector with the projection. -/
def ambientHorizontalExtension {n : ℕ} (A : E [⋀^Fin n]→L[ℂ] ℂ) :
    V E [⋀^Fin n]→L[ℂ] ℂ :=
  A.compContinuousLinearMap (ContinuousLinearMap.fst ℂ E ℂ)

def ambientHorizontalExtensionCLM (n : ℕ) :
    (E [⋀^Fin n]→L[ℂ] ℂ) →L[ℂ] (V E [⋀^Fin n]→L[ℂ] ℂ) :=
  ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.fst ℂ E ℂ)

theorem ambientHorizontalExtensionCLM_apply {n : ℕ} (A : E [⋀^Fin n]→L[ℂ] ℂ) :
    ambientHorizontalExtensionCLM n A = ambientHorizontalExtension A := rfl

theorem ambientTangentialCoefficient_horizontalExtension {n : ℕ} (A : E [⋀^Fin n]→L[ℂ] ℂ) :
    ambientTangentialCoefficient (ambientHorizontalExtension A) = A := by
  ext v
  rfl

theorem ambientNormalCoefficient_horizontalExtension {n : ℕ} (A : E [⋀^Fin (n + 1)]→L[ℂ] ℂ) :
    ambientNormalCoefficient (ambientHorizontalExtension A) = 0 := by
  ext v
  let u : Fin (n + 1) → E := Fin.cons 0 v
  change A ((ContinuousLinearMap.fst ℂ E ℂ) ∘ Fin.cons vertical (horizontal ∘ v)) = 0
  have hsplit : (ContinuousLinearMap.fst ℂ E ℂ) ∘ Fin.cons vertical (horizontal ∘ v) = u := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [hsplit]
  exact A.map_coord_zero 0 rfl

/-- Exterior multiplication by the ordinary normal differential,
with the normal covector in the first position. -/
def ambientVerticalExtension {n : ℕ} (A : E [⋀^Fin n]→L[ℂ] ℂ) :
    V E [⋀^Fin (n + 1)]→L[ℂ] ℂ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    ((ContinuousLinearMap.snd ℂ E ℂ).smulRight (ambientHorizontalExtension A))

def ambientVerticalExtensionCLM (n : ℕ) :
    (E [⋀^Fin n]→L[ℂ] ℂ) →L[ℂ] (V E [⋀^Fin (n + 1)]→L[ℂ] ℂ) :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℂ (V E) ℂ).comp
    ((ContinuousLinearMap.smulRightL ℂ (V E) (V E [⋀^Fin n]→L[ℂ] ℂ)
      (ContinuousLinearMap.snd ℂ E ℂ)).comp (ambientHorizontalExtensionCLM n))

theorem ambientVerticalExtensionCLM_apply {n : ℕ} (A : E [⋀^Fin n]→L[ℂ] ℂ) :
    ambientVerticalExtensionCLM n A = ambientVerticalExtension A := by
  simp only [ambientVerticalExtensionCLM,ambientVerticalExtension,ContinuousLinearMap.comp_apply,
    ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply,ambientHorizontalExtensionCLM_apply]
  rfl

theorem ambientTangentialCoefficient_verticalExtension {n : ℕ} (A : E [⋀^Fin n]→L[ℂ] ℂ) :
    ambientTangentialCoefficient (ambientVerticalExtension A) = 0 := by
  ext v
  change ambientVerticalExtension A (horizontal ∘ v) = 0
  simp [ambientVerticalExtension,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Function.comp_apply,horizontal]

theorem ambientNormalCoefficient_verticalExtension {n : ℕ} (A : E [⋀^Fin n]→L[ℂ] ℂ) :
    ambientNormalCoefficient (ambientVerticalExtension A) = A := by
  ext v
  change ambientVerticalExtension A (Fin.cons vertical (horizontal ∘ v)) = A v
  simp [ambientVerticalExtension,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_succ,ambientHorizontalExtension,horizontal,vertical,Fin.removeNth,
    Function.comp_def]

/-- Tangential restriction commutes with the exterior differential. -/
theorem ambientTangentialCoefficient_extDeriv {n : ℕ}
    (ω : V E → V E [⋀^Fin n]→L[ℂ] ℂ) (z : V E)
    (hω : DifferentiableAt ℂ ω z) :
    ambientTangentialCoefficient (extDeriv ω z) =
      extDeriv (fun x : E => ambientTangentialCoefficient (ω (x,z.2))) z.1 := by
  let i (x : E) := (x,z.2)
  have hi : ContDiff ℂ ⊤ i :=
    contDiff_id.prodMk contDiff_const
  have hω' : DifferentiableAt ℂ ω (i z.1) := hω
  have hf (x : E) : fderiv ℂ i x = horizontal :=
    (normalChart_horizontalSlice_hasFDerivAt z.2 x).fderiv
  have h := extDeriv_pullback hω' (hi.contDiffAt (x := z.1)) (by simp)
  simpa only [hf,ambientTangentialCoefficient] using h.symm

private theorem tangentialCoefficient_differentiableAt {n : ℕ}
    {ω : V E → V E [⋀^Fin n]→L[ℂ] ℂ} {z : V E}
    (hω : DifferentiableAt ℂ ω z) :
    DifferentiableAt ℂ (fun w => ambientTangentialCoefficient (ω w)) z := by
  let L : (V E [⋀^Fin n]→L[ℂ] ℂ) →L[ℂ] (E [⋀^Fin n]→L[ℂ] ℂ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM horizontal
  exact L.differentiableAt.comp z hω

private theorem normalCoefficient_differentiableAt {n : ℕ}
    {ω : V E → V E [⋀^Fin (n + 1)]→L[ℂ] ℂ} {z : V E}
    (hω : DifferentiableAt ℂ ω z) :
    DifferentiableAt ℂ (fun w => ambientNormalCoefficient (ω w)) z := by
  let A := (ContinuousLinearMap.apply ℂ (V E [⋀^Fin n]→L[ℂ] ℂ) (vertical (E := E))).comp
    (ContinuousAlternatingMap.curryLeftLI (n := n) (𝕜 := ℂ) (E := V E) (F := ℂ)).toContinuousLinearMap
  let L : (V E [⋀^Fin n]→L[ℂ] ℂ) →L[ℂ] (E [⋀^Fin n]→L[ℂ] ℂ) :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM horizontal
  exact L.differentiableAt.comp z (A.differentiableAt.comp z hω)

/-- Taking the normal coefficient of an exterior derivative gives the
normal derivative of the tangential coefficient minus the tangential
exterior derivative of the normal coefficient. -/
theorem ambientNormalCoefficient_extDeriv {n : ℕ}
    (ω : V E → V E [⋀^Fin (n + 1)]→L[ℂ] ℂ) (z : V E)
    (hω : DifferentiableAt ℂ ω z) :
    ambientNormalCoefficient (extDeriv ω z) =
      fderiv ℂ (fun w => ambientTangentialCoefficient (ω w)) z vertical -
      extDeriv (fun x : E => ambientNormalCoefficient (ω (x,z.2))) z.1 := by
  ext v
  let Vh : Fin (n + 1) → V E := horizontal ∘ v
  let Vn : Fin (n + 2) → V E := Fin.cons vertical Vh
  have hωₜ := tangentialCoefficient_differentiableAt hω
  have hωₙ := normalCoefficient_differentiableAt hω
  have hAff := normalChart_horizontalSlice_hasFDerivAt z.2 z.1
  have hω₂ : DifferentiableAt ℂ (fun x : E => ambientNormalCoefficient (ω (x,z.2))) z.1 := by
    change DifferentiableAt ℂ ((fun x : V E => ambientNormalCoefficient (ω x)) ∘
      (fun x : E => (x,z.2))) z.1
    exact hωₙ.comp z.1 hAff.differentiableAt
  change extDeriv ω z Vn =
    (fderiv ℂ (fun w => ambientTangentialCoefficient (ω w)) z vertical) v -
    extDeriv (fun x : E => ambientNormalCoefficient (ω (x,z.2))) z.1 v
  rw [extDeriv_apply hω,extDeriv_apply hω₂,Fin.sum_univ_succ]
  have h0 : (0 : Fin (n + 2)).removeNth Vn = Vh := by
    funext i
    simp [Vn,Fin.removeNth]
  have hs (i : Fin (n + 1)) :
      i.succ.removeNth Vn = Fin.cons vertical (horizontal ∘ i.removeNth v) := by
    change (Fin.cons vertical Vh) ∘ i.succ.succAbove =
      Fin.cons vertical (horizontal ∘ i.removeNth v)
    exact Fin.cons_comp_succ_succAbove vertical Vh i
  have htgt : fderiv ℂ (ω · Vh) z vertical =
      (fderiv ℂ (fun w => ambientTangentialCoefficient (ω w)) z vertical) v := by
    rw [← fderiv_continuousAlternatingMap_apply_const_apply hωₜ]
    rfl
  have hterm (i : Fin (n + 1)) :
      fderiv ℂ (ω · (i.succ.removeNth Vn)) z (Vn i.succ) =
        fderiv ℂ (fun x : E => ambientNormalCoefficient (ω (x,z.2)) (i.removeNth v)) z.1 (v i) := by
    rw [hs]
    let g (w : V E) := ω w (Fin.cons vertical (horizontal ∘ i.removeNth v))
    have hg : DifferentiableAt ℂ g z :=
      hω.continuousAlternatingMap_apply_const (Fin.cons vertical (horizontal ∘ i.removeNth v))
    have hchain := hg.hasFDerivAt.comp z.1 hAff
    have hh := congrArg (fun L : E →L[ℂ] ℂ => L (v i)) hchain.fderiv
    exact hh.symm
  rw [Fin.val_zero,pow_zero,one_smul,h0,show Vn 0 = vertical from rfl,htgt,sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hterm]
  simp [pow_succ,mul_neg,neg_smul]

/-- In the logarithmic frame the normal derivative is the Euler
derivative. This formula is an equality for the actual exterior
differential of the ambient form. -/
theorem ambientLogNormalCoefficient_extDeriv {n : ℕ}
    (form : V E → V E [⋀^Fin (n + 1)]→L[ℂ] ℂ) (z : V E)
    (hform : DifferentiableAt ℂ form z) :
    z.2 • ambientNormalCoefficient (extDeriv form z) =
      z.2 • fderiv ℂ (fun w => ambientTangentialCoefficient (form w)) z vertical -
      extDeriv (fun x : E => z.2 • ambientNormalCoefficient (form (x,z.2))) z.1 := by
  rw [ambientNormalCoefficient_extDeriv form z hform,smul_sub]
  congr 1
  exact (extDeriv_smul (x := z.1) z.2
    (fun x : E => ambientNormalCoefficient (form (x,z.2)))).symm

#print axioms ambientNormalCoefficient_extDeriv
#print axioms ambientTangentialCoefficient_extDeriv
#print axioms ambientNormalCoefficient_verticalExtension
#print axioms ambientLogNormalCoefficient_extDeriv

end
end MumfordUpstream.LogarithmicMeridian
