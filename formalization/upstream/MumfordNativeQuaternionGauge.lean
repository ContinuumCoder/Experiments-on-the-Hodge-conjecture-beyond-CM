import MumfordUpstream.MumfordNativeSplitGroup

/-! Complex conjugation in the same rational corestriction marking used
in the crossed pairing calculation. -/

namespace Mumford.AbelianPowerHodge

open Module
open OAI.AlgebraicGeometry.ComplexMultiplication.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.ScalarDescent.CM
open Mumford.QuaternionMatrixDescent Mumford.QuaternionSector Mumford.QuaternionTensor
open Mumford.QuaternionTriple
open Mumford.QuadraticSemilinearDescent
open scoped TensorProduct

noncomputable section

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

private abbrev H1 (A : AbelianVariety) := A.variety.rationalCohomology 1
private abbrev conj : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ

variable {F K E : Type*} [Field F] [NumberField F] [Algebra ℚ F] [NumberField.IsTotallyReal F]
  [Field K] [NumberField K] [Algebra ℚ K] [NumberField.IsCMField K]
  [Field E] [NumberField E] [Algebra ℚ E] [NumberField.IsCMField E]
  [Algebra F E] [Algebra K E] [Algebra K ℂ] [IsScalarTower ℚ F E]
  [IsScalarTower ℚ K E] [IsScalarTower ℚ K ℂ] [FiniteDimensional K E] [Algebra.IsSeparable K E]

/-- Compared in the original word basis, complex conjugation acts by
the conjugate of the coefficients followed by the tensor of the three
quaternion generators, with the inverse of the norm witness as scalar. -/
theorem nativeCorestrictionWordBasis_conjugation
    (hK : finrank ℚ K = 2) (hE : finrank K E = 3) (τ : Fin 3 ≃ (E →ₐ[K] ℂ))
    (labels : Fin 3 ≃ (F →ₐ[ℚ] ℂ)) (hLabels : ∀ i x, labels i x = τ i (algebraMap F E x))
    (b : F) (hb : b ≠ 0) (z : K) (hz : z ≠ 0) (hn : Algebra.norm ℚ z = Algebra.norm ℚ b)
    (a : K) (ha : a ≠ 0) (hga : TraceForm.cmFieldConjugation K a = -a)
    (A : AbelianVariety) (e : H1 A ≃ₗ[ℚ] fixedVectors (TraceForm.cmFieldConjugation K) (cmNormalizedQuaternionTensor τ b z))
    (v : ℂ ⊗[ℚ] H1 A) :
    let d := nativeCorestrictionWordBasis hK hE τ labels hLabels b hb z hz hn a ha hga A e
    d.equivFun (scalarConjugate ℚ ℂ (H1 A) conj v) =
      (algebraMap K ℂ z)⁻¹ • quadraticOperator conj.toRingEquiv (fun j => τ j (algebraMap F E b)) (d.equivFun v) := by
  let g := TraceForm.cmFieldConjugation K
  let J := cmNormalizedQuaternionTensor τ b z
  let h := cmNormalizedQuaternionTensor_comparison hK τ labels hLabels b hb z hz hn
  let r := rationalWordEquiv g J h.1 hK a ha hga τ hE
  let L := e.baseChange ℚ ℂ _ _
  let B (j : Fin 3) := τ j (algebraMap F E b)
  let c := algebraMap K ℂ z
  have hc : c ≠ 0 := (map_ne_zero (algebraMap K ℂ)).mpr hz
  simp only [nativeCorestrictionWordBasis, Basis.equivFun_ofEquivFun, LinearEquiv.trans_apply]
  change r (L (scalarConjugate ℚ ℂ (H1 A) conj v)) = c⁻¹ • quadraticOperator conj.toRingEquiv B (r (L v))
  induction v using TensorProduct.inductionOn with
  | tmul s x =>
    change r (conj s ⊗ₜ[ℚ] e x) = c⁻¹ • quadraticOperator conj.toRingEquiv B (r (s ⊗ₜ[ℚ] e x))
    rw [rationalWordEquiv_tmul, rationalWordEquiv_tmul]
    have hs (u : Word → ℂ) :
        quadraticOperator conj.toRingEquiv B (s • u) = conj s • quadraticOperator conj.toRingEquiv B u := by
      funext j
      simp [quadraticOperator, tensorSecondGenerator_mulVec, mul_left_comm]
    rw [hs, h.2, (mem_fixedVectors g J _).mp (e x).property]
    have hh : c⁻¹ * (conj s * c) = conj s := by
      rw [mul_left_comm, inv_mul_cancel₀ hc, mul_one]
    simp only [smul_smul]
    exact congrArg (fun q : ℂ => q • sectorCoordinates τ (e x).val) hh.symm
  | add x y hx hy => simp only [map_add, quadraticOperator_add, smul_add, hx, hy]

#print axioms nativeCorestrictionWordBasis_conjugation

/-- A rational comparison in the positive sector determines its action
in the opposite, inverse-quaternion gauge. Each word acquires the same
scalar `conj s / n` after its three local changes of basis. -/
theorem rational_map_cancel_negativeGauge
    {U V : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
    (R : U →ₗ[ℚ] V) (d : Basis Word ℂ (ℂ ⊗[ℚ] V))
    (B : Fin 3 → ℂ) (hB : ∀ i, B i ≠ 0) (n s : ℂ)
    (hConj : ∀ v, d.equivFun (scalarConjugate ℚ ℂ V conj v) =
      n⁻¹ • quadraticOperator conj.toRingEquiv B (d.equivFun v))
    (positive : Word → ℂ ⊗[ℚ] U)
    (hR : ∀ w, R.baseChange ℂ (positive w) = s • d w) (w : Word) :
    R.baseChange ℂ ((weight B w)⁻¹ • scalarConjugate ℚ ℂ U conj (positive (complement w))) =
      (conj s * n⁻¹) • d w := by
  classical
  let P := R.baseChange ℂ
  have hP (x : ℂ ⊗[ℚ] U) : P (scalarConjugate ℚ ℂ U conj x) = scalarConjugate ℚ ℂ V conj (P x) := by
    induction x using TensorProduct.inductionOn with
    | tmul t u => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have hR' (j : Word) : P (positive j) = s • d j := hR j
  have hcoord (u x : Word) : d.equivFun (d u) x = if x = u then 1 else 0 := by
    change d.repr (d u) x = _
    simp [Basis.repr_self, Finsupp.single_apply, eq_comm]
  have hwt : weight B w ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by
    split <;> simp_all
  change P (_ • _) = _
  apply d.equivFun.injective
  simp only [map_smul, hP, hConj, hR']
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, quadraticOperator, tensorSecondGenerator_mulVec,
    map_mul, hcoord]
  by_cases hx : x = w
  · subst x
    simp only [ite_true, map_one, mul_one, show conj.toRingEquiv s = conj s from rfl]
    calc
      _ = ((weight B w)⁻¹ * weight B w) * (conj s * n⁻¹) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hwt, one_mul]
  · have h' : complement x ≠ complement w := fun h => hx (by simpa only [complement_complement] using congrArg complement h)
    simp [hx, h']

#print axioms rational_map_cancel_negativeGauge

end

end Mumford.AbelianPowerHodge
