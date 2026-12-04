import MumfordUpstream.PolarizedHodgeAdjoint
import MumfordUpstream.HodgeConjugateTori
import MumfordUpstream.PolarizationTensor
import OAI.AlgebraicGeometry.ComplexMultiplication.ScalarDescent

/-! # Polarization adjoints in the rational centralizer of the Hodge orbit -/

namespace Mumford.HodgeCircle

open Matrix Module OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM ScalarDescent.CM
open Mumford.PolarizationTensor
open scoped TensorProduct

noncomputable section

set_option maxHeartbeats 900000

variable {U ι : Type*} [AddCommGroup U] [Module ℚ U]

local notation "VC" => Complexification U
private abbrev GalC := ℂ ≃ₐ[ℚ] ℂ
private abbrev SC (σ : GalC) : VC →ₗ[ℚ] VC := scalarConjugate ℚ ℂ U σ

private theorem coefficient_cancel (σ : GalC) (x : VC) : SC σ (SC σ.symm x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul c u => simp
  | add x y hx hy => simp [hx, hy]

private def orbitOperator (σ : GalC) (T : VC ≃ₗ[ℂ] VC) : VC ≃ₗ[ℂ] VC where
  toFun x := SC σ (T (SC σ.symm x))
  invFun x := SC σ (T.symm (SC σ.symm x))
  map_add' _ _ := by simp
  map_smul' c x := by simp [scalarConjugate_smul]
  left_inv x := by
    have h (y : VC) : SC σ.symm (SC σ y) = y := by simpa only [AlgEquiv.symm_symm] using coefficient_cancel σ.symm y
    simp only [h, LinearEquiv.symm_apply_apply, coefficient_cancel]
  right_inv x := by
    have h (y : VC) : SC σ.symm (SC σ y) = y := by simpa only [AlgEquiv.symm_symm] using coefficient_cancel σ.symm y
    simp only [h, LinearEquiv.apply_symm_apply, coefficient_cancel]

private theorem coefficient_repr (b : Basis ι ℚ U) (σ : GalC) (x : VC) (i : ι) :
    (b.baseChange ℂ).repr (SC σ x) i = σ ((b.baseChange ℂ).repr x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul c u => simp [Basis.baseChange_repr_tmul, Algebra.smul_def]
  | add x y hx hy => simp [hx, hy]

private theorem orbitOperator_matrix [Fintype ι] [LinearOrder ι] (b : Basis ι ℚ U) (σ : GalC) (T : VC ≃ₗ[ℂ] VC) :
    endomorphismMatrix (b.baseChange ℂ) (orbitOperator σ T).toLinearMap =
      σ.toRingHom.mapMatrix (endomorphismMatrix (b.baseChange ℂ) T.toLinearMap) := by
  ext i j
  unfold endomorphismMatrix
  change (b.baseChange ℂ).repr (SC σ (T (SC σ.symm ((b.baseChange ℂ) j)))) i = _
  have hb : SC σ.symm ((b.baseChange ℂ) j) = (b.baseChange ℂ) j := by
    rw [Basis.baseChange_apply, scalarConjugate_tmul, map_one]
  rw [hb, coefficient_repr]
  rfl

private theorem pairing_coefficient (B : LinearMap.BilinForm ℚ U) (σ : GalC) (x y : VC) :
    B.baseChange ℂ (SC σ x) (SC σ y) = σ (B.baseChange ℂ x y) := by
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]
  | tmul a u =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [map_add, hy, hz]
    | tmul b v => simp [LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def]

private theorem orbitOperator_preserves_polarization {H : WeightOneHodgeStructure U}
    (P : CM.Polarization.WeightOnePolarization H) (σ : GalC) (z : ℂˣ) (u v : VC) :
    P.form.baseChange ℂ (orbitOperator σ (weightOneEquiv H z) u) (orbitOperator σ (weightOneEquiv H z) v) =
      P.form.baseChange ℂ u v := by
  change P.form.baseChange ℂ (SC σ (weightOneEquiv H z (SC σ.symm u)))
    (SC σ (weightOneEquiv H z (SC σ.symm v))) = _
  rw [pairing_coefficient, hodgeCircle_preserves_polarization, ← pairing_coefficient, coefficient_cancel, coefficient_cancel]

private theorem polarization_right_separates {H : WeightOneHodgeStructure U}
    (P : CM.Polarization.WeightOnePolarization H) (v : VC)
    (hv : ∀ u, P.form.baseChange ℂ u v = 0) : v = 0 := by
  let := H.finiteDimensional
  let z := complexify (inverseTensor P.form P.nondegenerate)
  have hc : contract (P.form.baseChange ℂ) z = LinearMap.id := by
    dsimp only [z]
    rw [contract_complexify, contract_inverse, LinearMap.baseChange_id]
  have ht (w : VC ⊗[ℂ] VC) : contract (P.form.baseChange ℂ) w v = 0 := by
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, add_zero]
    | tmul u w => simp [hv]
  exact (DFunLike.congr_fun hc v).symm.trans (ht z)

private theorem adjoint_commutes_of_symplectic {H : WeightOneHodgeStructure U}
    (P : CM.Polarization.WeightOnePolarization H) (S : VC ≃ₗ[ℂ] VC)
    (hS : ∀ u v, P.form.baseChange ℂ (S u) (S v) = P.form.baseChange ℂ u v)
    (T : Module.End ℚ U) (hT : Commute S.toLinearMap (T.baseChange ℂ)) :
    Commute S.toLinearMap ((polarizationAdjoint P T).baseChange ℂ) := by
  apply LinearMap.ext
  intro v
  let B := P.form.baseChange ℂ
  let f := T.baseChange ℂ
  let g := (polarizationAdjoint P T).baseChange ℂ
  change S (g v) = g (S v)
  have hi (u : VC) : f (S.symm u) = S.symm (f u) := by
    apply S.injective
    rw [LinearEquiv.apply_symm_apply]
    have hs := LinearMap.congr_fun hT.eq (S.symm u)
    change S (f (S.symm u)) = f (S (S.symm u)) at hs
    rw [S.apply_symm_apply] at hs
    exact hs
  have hEq (u : VC) : B u (S (g v)) = B u (g (S v)) := calc
    B u (S (g v)) = B (S.symm u) (g v) := by simpa using hS (S.symm u) (g v)
    _ = B (f (S.symm u)) v := (polarizationAdjoint_complex_eq P T _ _).symm
    _ = B (S.symm (f u)) v := by rw [hi]
    _ = B (f u) (S v) := by simpa using (hS (S.symm (f u)) v).symm
    _ = B u (g (S v)) := polarizationAdjoint_complex_eq P T _ _
  apply sub_eq_zero.mp
  apply polarization_right_separates P
  intro u
  change B u (S (g v) - g (S v)) = 0
  rw [map_sub, hEq, sub_self]

/-- The true rational centralizer of all coefficient conjugates of the
Hodge circle is closed under the weight-one polarization adjoint. -/
theorem orbitCentralizer_preserved_by_adjoint [Fintype ι] [LinearOrder ι]
    (H : WeightOneHodgeStructure U) (b : Basis ι ℚ U) (P : CM.Polarization.WeightOnePolarization H)
    (T : Module.End ℚ U)
    (hT : ∀ X ∈ conjugatesOfCircle H b,
      Commute X (endomorphismMatrix (b.baseChange ℂ) (T.baseChange ℂ))) :
    ∀ X ∈ conjugatesOfCircle H b,
      Commute X (endomorphismMatrix (b.baseChange ℂ) ((polarizationAdjoint P T).baseChange ℂ)) := by
  rintro X ⟨⟨σ, z⟩, rfl⟩
  let S := orbitOperator σ (weightOneEquiv H z)
  let M := LinearMap.toMatrixAlgEquiv (b.baseChange ℂ)
  have hM (f : Module.End ℂ VC) : M f = endomorphismMatrix (b.baseChange ℂ) f := by
    ext i j
    exact LinearMap.toMatrixAlgEquiv_apply _ _ _ _
  have hX : M S.toLinearMap = σ.toRingHom.mapMatrix (endomorphismMatrix (b.baseChange ℂ) (weightOneAction H z)) :=
    (hM _).trans (orbitOperator_matrix b σ (weightOneEquiv H z))
  have hc : Commute S.toLinearMap (T.baseChange ℂ) := by
    apply M.injective
    rw [map_mul, map_mul, hX, hM (T.baseChange ℂ)]
    exact hT _ ⟨⟨σ,z⟩, rfl⟩
  have he := (adjoint_commutes_of_symplectic P S (orbitOperator_preserves_polarization P σ z) T hc).map M
  rwa [hX, hM] at he

#print axioms orbitCentralizer_preserved_by_adjoint

end

end Mumford.HodgeCircle
