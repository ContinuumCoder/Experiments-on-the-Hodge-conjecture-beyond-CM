import MumfordUpstream.LogarithmicNormalTopForm
import MumfordUpstream.LogarithmicEquationThom
import Mumford.ExteriorPoleDerivative

/-! Exact reduction of a double pole in a genuine smooth complex normal
coordinate, with the signed contraction in the fixed top volume. -/

namespace MumfordUpstream.LogarithmicMeridian

open ContinuousAlternatingMap Filter Set TopologicalSpace
open OAI.AlgebraicGeometry.ComplexMultiplication.FormRestrictScalars
open OAI.Analysis.DifferentialForms.Manifold
open scoped ContDiff Manifold

noncomputable section

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V]

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
private theorem extDeriv_smul_normalContraction {n : ℕ}
    (b : Module.Basis (Fin (n+1)) ℂ V) (B : V [⋀^Fin (n+1)]→L[ℂ] ℂ)
    {g : V → ℂ} {z : V} (hg : DifferentiableAt ℂ g z) :
    extDeriv (fun y => g y • B.curryLeft (b 0)) z = fderiv ℂ g z (b 0) • B := by
  let A := B.curryLeft (b 0)
  let lhs := extDeriv (fun y => g y • A) z
  let rhs := fderiv ℂ g z (b 0) • B
  have hEq : lhs b = rhs b := by
    change extDeriv (fun y => g y • A) z b = _
    have hdf : fderiv ℂ (fun y => g y • A) z = (fderiv ℂ g z).smulRight A :=
      (hg.hasFDerivAt.smul_const A).fderiv
    rw [extDeriv, alternatizeUncurryFin_apply, hdf]
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply]
    rw [Finset.sum_eq_single (0 : Fin (n+1))]
    · change (-1 : ℤ) ^ ((0 : Fin (n+1)) : ℕ) •
          (fderiv ℂ g z (b 0) • B (Matrix.vecCons (b 0) ((0 : Fin (n+1)).removeNth b))) =
        fderiv ℂ g z (b 0) • B b
      rw [smul_comm, ← map_insertNth, Fin.insertNth_self_removeNth]
    · intro i _ hi
      let w := i.insertNth (b 0) (i.removeNth b)
      have hwi : w i = b 0 := Fin.insertNth_apply_same _ _ _
      have hw0 : w 0 = b 0 := by
        change i.insertNth (b 0) (i.removeNth b) 0 = b 0
        rw [Fin.insertNth_removeNth, Function.update_of_ne (Ne.symm hi)]
      have hw : B w = 0 := B.map_eq_zero_of_eq _ (hwi.trans hw0.symm) hi
      have hz : B (Matrix.vecCons (b 0) (i.removeNth b)) = 0 := by
        rw [← neg_one_pow_smul_map_insertNth, ← show w = i.insertNth (b 0) (i.removeNth b) from rfl,
          hw, smul_zero]
      change (-1 : ℤ) ^ (i : ℕ) •
        (fderiv ℂ g z (b i) • B (Matrix.vecCons (b 0) (i.removeNth b))) = 0
      rw [hz, smul_zero, smul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have hAlt : lhs.toAlternatingMap = rhs.toAlternatingMap := by
    rw [AlternatingMap.eq_smul_basis_det b lhs.toAlternatingMap,
      AlternatingMap.eq_smul_basis_det b rhs.toAlternatingMap]
    exact congrArg (fun c : ℂ => c • b.det) hEq
  apply ContinuousAlternatingMap.ext
  intro v
  exact congrArg (fun A₀ : V [⋀^Fin (n+1)]→ₗ[ℂ] ℂ => A₀ v) hAlt

/-- In a normal-first complex basis the smooth exterior derivative of
the scalar tangential top form is the indicated ordinary normal
derivative times the original ambient volume. -/
theorem scalarTopForm_d_normalContraction {n : ℕ} (W : Opens V)
    (b : Module.Basis (Fin (n+1)) ℂ V) (B : V [⋀^Fin (n+1)]→L[ℂ] ℂ)
    (g : V → ℂ) (hg : ContDiffOn ℝ ∞ g W) (hHol : DifferentiableOn ℂ g W)
    (hDerivative : ContDiffOn ℝ ∞ (fun y => fderiv ℂ g y (b 0)) W) :
    Algebra.SmoothManifoldForm.d (scalarTopForm W (B.curryLeft (b 0)) g hg) =
      scalarTopForm W B (fun y => fderiv ℂ g y (b 0)) hDerivative := by
  unfold scalarTopForm
  rw [OpenEquivalence.smoothOpenManifoldEquiv_d]
  apply congrArg (OpenEquivalence.smoothOpenManifoldEquiv W (n+1))
  apply OpenD.SmoothOpenForm.ext
  intro x
  rw [OpenD.SmoothOpenForm.d_ofRaw_apply,OpenD.SmoothOpenForm.ofRaw_apply]
  let A := B.curryLeft (b 0)
  have hDiff := (hHol x.val x.property).differentiableAt (W.isOpen.mem_nhds x.property)
  change extDeriv (fun y => (g y • A).restrictScalars ℝ) x.val =
    fderiv ℂ g x.val (b 0) • B.restrictScalars ℝ
  rw [extDeriv_restrictScalars _ (hDiff.smul_const A), extDeriv_smul_normalContraction b B hDiff]
  rfl

#print axioms scalarTopForm_d_normalContraction

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
/-- Evaluating the holomorphic derivative in a fixed transverse
direction again gives a holomorphic scalar. -/
theorem analyticOnNhd_normalDerivative {W : Opens V} {g : V → ℂ}
    (hg : AnalyticOnNhd ℂ g W) (v : V) :
    AnalyticOnNhd ℂ (fun y => fderiv ℂ g y v) W := by
  intro y hy
  let ev := ContinuousLinearMap.apply ℂ ℂ v
  exact (ev.analyticAt _).comp (hg y hy).fderiv

omit [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] in
private theorem fderiv_div_normal {g : V → ℂ} {z v : V}
    (hg : DifferentiableAt ℂ g z) (w : V →L[ℂ] ℂ) (hz : w z ≠ 0) (hv : w v = 1) :
    fderiv ℂ (fun y => g y / w y) z v =
      fderiv ℂ g z v / w z - g z / (w z)^2 := by
  have hw₀ := w.differentiableAt (x := z)
  have hw₁ : DifferentiableAt ℂ (fun y => (w y)⁻¹) z :=
    (differentiableAt_inv hz).comp z hw₀
  simp only [div_eq_mul_inv]
  rw [fderiv_fun_mul hg hw₁]
  simp only [_root_.add_apply, _root_.smul_apply]
  rw [Mumford.fderiv_inverse_apply hw₀ hz, w.fderiv, hv]
  simp only [smul_eq_mul, mul_one, inv_pow]
  ring

/-- For an analytic numerator on a punctured normal chart, the smooth
top differential with a double pole differs from the logarithmic
differential with numerator equal to its normal derivative by the
exterior derivative of the contracted simple pole. -/
theorem exists_scalarDoublePole_reduction {n : ℕ} (W : Opens V)
    (b : Module.Basis (Fin (n+1)) ℂ V) (B : V [⋀^Fin (n+1)]→L[ℂ] ℂ)
    (w : V →L[ℂ] ℂ) (hw : w (b 0) = 1) (hW : ∀ z ∈ (W : Set V), w z ≠ 0)
    (g : V → ℂ) (hg : AnalyticOnNhd ℂ g W) :
    ∃ (hPrimitive : ContDiffOn ℝ ∞ (fun z => g z / w z) W)
      (hDouble : ContDiffOn ℝ ∞ (fun z => g z / (w z)^2) W)
      (hSimple : ContDiffOn ℝ ∞ (fun z => fderiv ℂ g z (b 0) / w z) W),
      scalarTopForm W B (fun z => fderiv ℂ g z (b 0) / w z) hSimple =
        scalarTopForm W B (fun z => g z / (w z)^2) hDouble +
          Algebra.SmoothManifoldForm.d
            (scalarTopForm W (B.curryLeft (b 0)) (fun z => g z / w z) hPrimitive) := by
  let primitive := fun z => g z / w z
  let double := fun z => g z / (w z)^2
  let simple := fun z => fderiv ℂ g z (b 0) / w z
  have hP : AnalyticOnNhd ℂ primitive W := by
    intro z hz
    exact (hg z hz).div (w.analyticAt z) (hW z hz)
  have hD : AnalyticOnNhd ℂ double W := by
    intro z hz
    exact (hg z hz).div ((w.analyticAt z).pow 2) (pow_ne_zero _ (hW z hz))
  have hS : AnalyticOnNhd ℂ simple W := by
    intro z hz
    exact ((analyticOnNhd_normalDerivative hg (b 0)) z hz).div (w.analyticAt z) (hW z hz)
  have hSmooth {a : V → ℂ} (ha : AnalyticOnNhd ℂ a W) : ContDiffOn ℝ ∞ a W :=
    fun z hz => ((ha z hz).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  refine ⟨hSmooth hP,hSmooth hD,hSmooth hS,?_⟩
  rw [scalarTopForm_d_normalContraction W b B primitive (hSmooth hP)
    (fun z hz => (hP z hz).differentiableAt.differentiableWithinAt)
    (hSmooth (analyticOnNhd_normalDerivative hP (b 0))), ← scalarTopForm_add]
  apply scalarTopForm_congr
  intro z hz
  change simple z = double z + fderiv ℂ primitive z (b 0)
  rw [show primitive = (fun y => g y / w y) from rfl,
    fderiv_div_normal (hg z hz).differentiableAt w (hW z hz) hw]
  change simple z = double z + (simple z - double z)
  abel

#print axioms exists_scalarDoublePole_reduction

/-- Passing to ordinary Betti cohomology kills an actual exterior
boundary, with the same smooth de Rham comparison used for the
local Thom residue. -/
theorem smoothClosedFormBettiClass_eq_of_exact
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {n : ℕ}
    (a b : ManifoldDeRham.manifoldClosedForms E X (n+1))
    (primitive : Algebra.SmoothManifoldForm E X n)
    (h : a.val = b.val + Algebra.SmoothManifoldForm.d primitive) :
    smoothClosedFormBettiClass (n+1) a = smoothClosedFormBettiClass (n+1) b := by
  unfold smoothClosedFormBettiClass
  rw [(ClassRepresentatives.manifoldDeRhamFormClass_eq_iff E X (n+1) a b).mpr ⟨primitive, by
    change Algebra.SmoothManifoldForm.d primitive = a.val - b.val
    rw [h]
    abel⟩]

#print axioms smoothClosedFormBettiClass_eq_of_exact

/-- Normal reduction preserves the ordinary Betti class of the smooth
top form, with both representatives evaluated in the original
ordered coordinate volume. -/
theorem exists_scalarDoublePole_BettiReduction {n : ℕ} [FiniteDimensional ℂ V] (W : Opens V)
    (b : Module.Basis (Fin (n+1)) ℂ V) (B : V [⋀^Fin (n+1)]→L[ℂ] ℂ)
    (w : V →L[ℂ] ℂ) (hw : w (b 0) = 1) (hW : ∀ z ∈ (W : Set V), w z ≠ 0)
    (g : V → ℂ) (hg : AnalyticOnNhd ℂ g W) :
    ∃ (double simple : ManifoldDeRham.manifoldClosedForms V W (n+1)),
      (∀ (z : W) (v : Fin (n+1) → TangentSpace 𝓘(ℝ,V) z),
        double.val z v = g z.val / (w z.val)^2 *
          B (fun i => OpenEquivalence.openTangentEquiv z (v i))) ∧
      (∀ (z : W) (v : Fin (n+1) → TangentSpace 𝓘(ℝ,V) z),
        simple.val z v = fderiv ℂ g z.val (b 0) / w z.val *
          B (fun i => OpenEquivalence.openTangentEquiv z (v i))) ∧
      smoothClosedFormBettiClass (n+1) double = smoothClosedFormBettiClass (n+1) simple := by
  obtain ⟨hP,hD,hS,h⟩ := exists_scalarDoublePole_reduction W b B w hw hW g hg
  have hDim : Module.finrank ℂ V < (n+1)+1 := by
    rw [Module.finrank_eq_card_basis b,Fintype.card_fin]
    exact Nat.lt_succ_self _
  have hD' : DifferentiableOn ℂ (fun z => g z / (w z)^2) W := by
    intro z hz
    exact ((hg z hz).div ((w.analyticAt z).pow 2)
      (pow_ne_zero _ (hW z hz))).differentiableAt.differentiableWithinAt
  have hS' : DifferentiableOn ℂ (fun z => fderiv ℂ g z (b 0) / w z) W := fun z hz =>
    (((analyticOnNhd_normalDerivative hg (b 0)) z hz).div (w.analyticAt z)
      (hW z hz)).differentiableAt.differentiableWithinAt
  let d : ManifoldDeRham.manifoldClosedForms V W (n+1) :=
    ⟨scalarTopForm W B _ hD,scalarTopForm_closed W B _ hD hD' hDim⟩
  let s : ManifoldDeRham.manifoldClosedForms V W (n+1) :=
    ⟨scalarTopForm W B _ hS,scalarTopForm_closed W B _ hS hS' hDim⟩
  refine ⟨d,s,?_,?_,(smoothClosedFormBettiClass_eq_of_exact s d
    (scalarTopForm W (B.curryLeft (b 0)) _ hP) h).symm⟩
  · intro z v
    change scalarTopForm W B _ hD z v = _
    unfold scalarTopForm
    rw [OpenEquivalence.smoothOpenManifoldEquiv_apply,OpenD.SmoothOpenForm.ofRaw_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,ContinuousAlternatingMap.smul_apply]
    rfl
  · intro z v
    change scalarTopForm W B _ hS z v = _
    unfold scalarTopForm
    rw [OpenEquivalence.smoothOpenManifoldEquiv_apply,OpenD.SmoothOpenForm.ofRaw_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,ContinuousAlternatingMap.smul_apply]
    rfl

#print axioms exists_scalarDoublePole_BettiReduction

end
end MumfordUpstream.LogarithmicMeridian
