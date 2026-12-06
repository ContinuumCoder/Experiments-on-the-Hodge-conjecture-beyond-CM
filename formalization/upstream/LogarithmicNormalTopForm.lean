import MumfordUpstream.LogarithmicNormalDivision
import OAI.AlgebraicGeometry.ComplexMultiplication.FormRestrictScalars
import OAI.Analysis.DifferentialForms.Manifold.ClosedPullback
import OAI.Analysis.DifferentialForms.Manifold.OpenEquivalence
import OAI.Analysis.DifferentialForms.Manifold.LocalNormedFormEquivalence

/-! The regular correction of a scalar logarithmic top differential
extends as a closed differential across the normal section. -/

namespace MumfordUpstream.LogarithmicMeridian

open TopologicalSpace Set
open OAI.AlgebraicGeometry.ComplexMultiplication.FormRestrictScalars
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]

/-- A smooth scalar coefficient times a fixed complex alternating
volume, realized as the actual form on the open chart. -/
def scalarTopForm {n : ℕ} (W : Opens V) (B : V [⋀^Fin n]→L[ℂ] ℂ)
    (g : V → ℂ) (hg : ContDiffOn ℝ ∞ g W) : Algebra.SmoothManifoldForm V W n :=
  OpenEquivalence.smoothOpenManifoldEquiv W n
    (OpenD.SmoothOpenForm.ofRaw W (fun y => g y • B.restrictScalars ℝ) (hg.smul contDiffOn_const))

omit [FiniteDimensional ℂ V] in
theorem scalarTopForm_restrict {n : ℕ} {U W : Opens V} (h : U ≤ W)
    (B : V [⋀^Fin n]→L[ℂ] ℂ) (g : V → ℂ) (hg : ContDiffOn ℝ ∞ g W) :
    Algebra.SmoothManifoldForm.pullback (Opens.inclusion h) (contMDiff_inclusion h)
      (scalarTopForm W B g hg) = scalarTopForm U B g (hg.mono h) := by
  let a := OpenD.SmoothOpenForm.ofRaw W (fun y => g y • B.restrictScalars ℝ) (hg.smul contDiffOn_const)
  let b := (LocalNormedFormEquivalence.localNormedFormEquiv W n).symm a
  have hb : LocalNormedFormEquivalence.localNormedFormEquiv W n b = a :=
    (LocalNormedFormEquivalence.localNormedFormEquiv W n).apply_symm_apply a
  have hA : OpenEquivalence.smoothOpenManifoldEquiv W n a =
      IntrinsicOpenEquivalence.intrinsicOpenFormEquiv V W n b := by
    rw [← hb]
    exact (OpenEquivalence.smoothOpenManifoldEquiv W n).apply_symm_apply _
  have hB : OpenEquivalence.smoothOpenManifoldEquiv U n (OpenD.SmoothOpenForm.restrict h a) =
      IntrinsicOpenEquivalence.intrinsicOpenFormEquiv V U n (Open.SmoothOpenManifoldForm.restrict h b) := by
    rw [← hb, ← LocalNormedFormEquivalence.localNormedFormEquiv_restrict]
    exact (OpenEquivalence.smoothOpenManifoldEquiv U n).apply_symm_apply _
  change Algebra.SmoothManifoldForm.pullback (Opens.inclusion h) (contMDiff_inclusion h)
    (OpenEquivalence.smoothOpenManifoldEquiv W n a) =
      OpenEquivalence.smoothOpenManifoldEquiv U n (OpenD.SmoothOpenForm.restrict h a)
  rw [hA,hB,IntrinsicOpenEquivalence.intrinsicOpenFormEquiv_restrict]

omit [FiniteDimensional ℂ V] in
theorem scalarTopForm_add {n : ℕ} (W : Opens V) (B : V [⋀^Fin n]→L[ℂ] ℂ)
    (g₁ g₂ : V → ℂ) (h₁ : ContDiffOn ℝ ∞ g₁ W) (h₂ : ContDiffOn ℝ ∞ g₂ W) :
    scalarTopForm W B (g₁+g₂) (h₁.add h₂) =
      scalarTopForm W B g₁ h₁ + scalarTopForm W B g₂ h₂ := by
  unfold scalarTopForm
  rw [← map_add]
  apply congrArg (OpenEquivalence.smoothOpenManifoldEquiv W n)
  apply OpenD.SmoothOpenForm.ext
  intro x
  simp only [OpenD.SmoothOpenForm.ofRaw_apply, OpenD.SmoothOpenForm.add_apply, Pi.add_apply]
  apply ContinuousAlternatingMap.ext
  intro v
  change (g₁ x.val + g₂ x.val) * B v = g₁ x.val * B v + g₂ x.val * B v
  exact add_mul _ _ _

omit [FiniteDimensional ℂ V] in
theorem scalarTopForm_congr {n : ℕ} (W : Opens V) (B : V [⋀^Fin n]→L[ℂ] ℂ)
    (g₁ g₂ : V → ℂ) (h₁ : ContDiffOn ℝ ∞ g₁ W) (h₂ : ContDiffOn ℝ ∞ g₂ W)
    (he : Set.EqOn g₁ g₂ W) :
    scalarTopForm W B g₁ h₁ = scalarTopForm W B g₂ h₂ := by
  unfold scalarTopForm
  apply congrArg (OpenEquivalence.smoothOpenManifoldEquiv W n)
  apply OpenD.SmoothOpenForm.ext
  intro x
  exact congrArg (fun a : ℂ => a • B.restrictScalars ℝ) (he x.property)

/-- Real smoothness and complex differentiability of the coefficient
suffice for the actual smooth top form to be closed. -/
theorem scalarTopForm_closed {n : ℕ} (W : Opens V) (B : V [⋀^Fin n]→L[ℂ] ℂ)
    (g : V → ℂ) (hg : ContDiffOn ℝ ∞ g W) (holo : DifferentiableOn ℂ g W)
    (hDim : Module.finrank ℂ V < n + 1) :
    Algebra.SmoothManifoldForm.d (scalarTopForm W B g hg) = 0 := by
  unfold scalarTopForm
  rw [OpenEquivalence.smoothOpenManifoldEquiv_d]
  have hRaw : OpenD.SmoothOpenForm.d
      (OpenD.SmoothOpenForm.ofRaw W (fun y => g y • B.restrictScalars ℝ)
        (hg.smul contDiffOn_const)) = 0 := by
    apply OpenD.SmoothOpenForm.ext
    intro z
    rw [OpenD.SmoothOpenForm.d_ofRaw_apply]
    have hd : DifferentiableAt ℂ (fun y => g y • B) z.val :=
      ((holo z.val z.property).differentiableAt (W.isOpen.mem_nhds z.property)).smul_const B
    have h : extDeriv (fun y => g y • B) z.val = 0 := by
      apply ContinuousAlternatingMap.ext
      intro v
      exact (extDeriv (fun y => g y • B) z.val).toAlternatingMap.map_linearDependent v (fun hv => by
        have hcard := hv.fintype_card_le_finrank
        simp only [Fintype.card_fin] at hcard
        exact (Nat.not_lt_of_ge hcard) hDim)
    have hD := extDeriv_restrictScalars (fun y => g y • B) hd
    change extDeriv (fun y => (g y • B).restrictScalars ℝ) z.val = 0
    rw [hD,h]
    rfl
  rw [hRaw,map_zero]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [FiniteDimensional ℂ E]

/-- For a scalar logarithmic top form on an actual product normal
chart, subtraction of the numerator on the normal section produces
a closed regular correction on the entire ambient chart. -/
theorem exists_closed_normalCorrection {n : ℕ} (W : Opens (E × ℂ))
    (hW : ∀ z ∈ (W : Set (E × ℂ)), ∀ t ∈ Icc (0:ℝ) 1, (z.1,t • z.2) ∈ W)
    (B : (E × ℂ) [⋀^Fin n]→L[ℂ] ℂ)
    (f : E × ℂ → ℂ) (hf : AnalyticOnNhd ℂ f W)
    (hDim : Module.finrank ℂ (E × ℂ) < n + 1) :
    ∃ (g : E × ℂ → ℂ) (hg : ContDiffOn ℝ ∞ g W),
      Algebra.SmoothManifoldForm.d (scalarTopForm W B g hg) = 0 ∧
      ∀ z ∈ W, z.2 ≠ 0 → f z / z.2 = f (z.1,0) / z.2 + g z := by
  obtain ⟨g,hg,holo,h⟩ := exists_holomorphic_normalQuotient W hW f hf
  refine ⟨g,hg,scalarTopForm_closed W B g hg holo hDim,?_⟩
  intro z hz hn
  have hh := h z hz
  have hs : f z = f (z.1,0) + z.2 * g z := by linear_combination hh
  rw [hs,add_div,mul_comm z.2,mul_div_cancel_right₀ _ hn]

#print axioms exists_closed_normalCorrection

/-- The regular correction for an actual logarithmic top form is an
identity of smooth manifold forms on the open complement, with a closed
ambient summand. -/
theorem exists_closed_normalCorrection_form {n : ℕ} {U W : Opens (E × ℂ)}
    (hle : U ≤ W) (hP : ∀ z ∈ (U : Set (E × ℂ)), z.2 ≠ 0)
    (hW : ∀ z ∈ (W : Set (E × ℂ)), ∀ t ∈ Icc (0:ℝ) 1, (z.1,t • z.2) ∈ W)
    (B : (E × ℂ) [⋀^Fin n]→L[ℂ] ℂ)
    (f : E × ℂ → ℂ) (hf : AnalyticOnNhd ℂ f W)
    (hDim : Module.finrank ℂ (E × ℂ) < n + 1)
    (hPole : ContDiffOn ℝ ∞ (fun z : E × ℂ => f z / z.2) U)
    (hResidue : ContDiffOn ℝ ∞ (fun z : E × ℂ => f (z.1,0) / z.2) U) :
    ∃ a : ManifoldDeRham.manifoldClosedForms (E × ℂ) W n,
      scalarTopForm U B (fun z => f z / z.2) hPole =
        scalarTopForm U B (fun z => f (z.1,0) / z.2) hResidue +
          Algebra.SmoothManifoldForm.pullback (Opens.inclusion hle)
            (contMDiff_inclusion hle) a.val := by
  obtain ⟨g,hg,hClosed,hEq⟩ := exists_closed_normalCorrection W hW B f hf hDim
  refine ⟨⟨scalarTopForm W B g hg,hClosed⟩,?_⟩
  rw [scalarTopForm_restrict hle B g hg, ← scalarTopForm_add]
  apply scalarTopForm_congr
  intro z hz
  exact hEq z (hle hz) (hP z hz)

#print axioms exists_closed_normalCorrection_form

end
end MumfordUpstream.LogarithmicMeridian
