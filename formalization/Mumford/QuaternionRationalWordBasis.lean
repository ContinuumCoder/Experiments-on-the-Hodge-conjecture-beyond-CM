import Mumford.QuadraticSemilinearDescent
import Mumford.QuaternionCoefficientTransport
import Mumford.QuaternionOperatorDescent

/-! Scalar extension of the normalized rational fixed module in the split
word coordinates. The two quadratic cosets give respectively coefficient
relabelling and coefficient relabelling followed by quaternion conjugation. -/

namespace Mumford.QuaternionMatrixDescent

open Module TensorProduct Mumford.QuaternionTriple Mumford.QuaternionSector
open Mumford.QuaternionTensor Mumford.QuadraticSemilinearDescent
open scoped TensorProduct

noncomputable section

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {K E L : Type*} [Field K] [Field E] [Field L]
  [Algebra ℚ K] [Algebra ℚ E] [Algebra ℚ L] [Algebra K E] [Algebra K L]
  [IsScalarTower ℚ K E] [IsScalarTower ℚ K L]
  [FiniteDimensional ℚ K] [FiniteDimensional K E] [Algebra.IsSeparable K E] [IsAlgClosed L]

variable (g : K ≃ₐ[ℚ] K) (J : TensorModule K E →ₛₗ[g.toRingHom] TensorModule K E)
  (hJ : Function.Involutive J) (hK : finrank ℚ K = 2) (a : K) (ha : a ≠ 0) (hga : g a = -a)
  (τ : Fin 3 ≃ (E →ₐ[K] L)) (hE : finrank K E = 3)

/-- Base extension first across the quadratic field and then across the
splitting field gives precisely the ordinary split word coordinates. -/
def rationalWordEquiv : (L ⊗[ℚ] fixedVectors g J) ≃ₗ[L] SplitModule L :=
  (TensorProduct.AlgebraTensorModule.congr
    (TensorProduct.AlgebraTensorModule.rid K L L).symm
    (LinearEquiv.refl ℚ (fixedVectors g J))).trans
  ((TensorProduct.AlgebraTensorModule.assoc ℚ K L L K (fixedVectors g J)).trans
    (((fixedTensorEquiv g J hJ hK a ha hga).baseChange K L _ _).trans (sectorCoordinateEquiv τ hE)))

omit [IsScalarTower ℚ K E] in
theorem rationalWordEquiv_tmul (s : L) (w : fixedVectors g J) :
    rationalWordEquiv g J hJ hK a ha hga τ hE (s ⊗ₜ[ℚ] w) = s • sectorCoordinates τ w.val := by
  simp [rationalWordEquiv, sectorCoordinateEquiv_tmul]

private abbrev coefficientConjugate (σ : L ≃ₐ[ℚ] L) :
    (L ⊗[ℚ] fixedVectors g J) →ₗ[ℚ] (L ⊗[ℚ] fixedVectors g J) :=
  TensorProduct.map σ.toLinearMap LinearMap.id

omit [IsScalarTower ℚ K E] in
/-- For automorphisms that fix the quadratic field, the ordinary rational
coefficient action is exactly the arithmetic action on the cubic sectors. -/
theorem rationalWordEquiv_conjugate_over_quadratic (ρ : L ≃ₐ[K] L)
    (x : L ⊗[ℚ] fixedVectors g J) :
    rationalWordEquiv g J hJ hK a ha hga τ hE (coefficientConjugate g J (ρ.restrictScalars ℚ) x) =
      sectorGaloisAction τ ρ (rationalWordEquiv g J hJ hK a ha hga τ hE x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s w =>
    change rationalWordEquiv g J hJ hK a ha hga τ hE (ρ s ⊗ₜ[ℚ] w) = _
    simp only [rationalWordEquiv_tmul, map_smulₛₗ, sectorGaloisAction_coordinates]
    rfl
  | add x y hx hy => simp only [map_add, (sectorGaloisAction τ ρ).map_add, hx, hy]

omit [Algebra ℚ L] [IsAlgClosed L] in
private theorem quadratic_smul (t : L ≃+* L) (B : Fin 3 → L) (s : L) (v : SplitModule L) :
    quadraticOperator t B (s • v) = t s • quadraticOperator t B v := by
  funext j
  simp [quadraticOperator, tensorSecondGenerator_mulVec, mul_left_comm]

omit [IsScalarTower ℚ K E] in
/-- In the other coset, the chosen extension `t` of the quadratic
involution is applied after the `K`-linear coefficient automorphism.
The scalar is exactly the inverse of the norm normalization. -/
theorem rationalWordEquiv_conjugate_other_coset (ρ : L ≃ₐ[K] L) (t : L ≃ₐ[ℚ] L)
    (B : Fin 3 → L) (n : L) (hn : n ≠ 0)
    (hNorm : ∀ (w : TensorModule K E), quadraticOperator t.toRingEquiv B (sectorCoordinates τ w) =
      n • sectorCoordinates τ (J w)) (x : L ⊗[ℚ] fixedVectors g J) :
    rationalWordEquiv g J hJ hK a ha hga τ hE (coefficientConjugate g J ((ρ.restrictScalars ℚ).trans t) x) =
      n⁻¹ • quadraticOperator t.toRingEquiv B (sectorGaloisAction τ ρ (rationalWordEquiv g J hJ hK a ha hga τ hE x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul s w =>
    change rationalWordEquiv g J hJ hK a ha hga τ hE (t (ρ s) ⊗ₜ[ℚ] w) = _
    have hw := (mem_fixedVectors g J w.val).1 w.property
    simp only [rationalWordEquiv_tmul, map_smulₛₗ, sectorGaloisAction_coordinates, quadratic_smul, hNorm, hw, smul_smul]
    rw [mul_left_comm, inv_mul_cancel₀ hn, mul_one]
    rfl
  | add x y hx hy => simp only [map_add, (sectorGaloisAction τ ρ).map_add, quadraticOperator_add, smul_add, hx, hy]

omit [Algebra ℚ E] [IsScalarTower ℚ K E] [FiniteDimensional ℚ K] [FiniteDimensional K E]
  [Algebra.IsSeparable K E] [IsAlgClosed L] in
/-- The explicit tensor matrix units for the second coset give the same
operator as the arithmetic quadratic operation on the cubic sectors. -/
theorem coordinateCoefficientTransport_other_coset (ρ : L ≃ₐ[K] L) (t : L ≃ₐ[ℚ] L)
    (B : Fin 3 → L) (hB : ∀ j, B j ≠ 0) (v : SplitModule L) :
    coordinateCoefficientTransport ((ρ.restrictScalars ℚ).trans t).toRingEquiv (embeddingPerm τ ρ)
      (fun j => secondGeneratorUnit (B j) (hB j)) v =
      quadraticOperator t.toRingEquiv B (sectorGaloisAction τ ρ v) := by
  simp only [coordinateCoefficientTransport, secondGeneratorUnit_coe, quadraticOperator]
  rfl

omit [Algebra ℚ E] [IsScalarTower ℚ K E] [FiniteDimensional ℚ K] [FiniteDimensional K E]
  [Algebra.IsSeparable K E] [IsAlgClosed L] in
/-- On the quadratic-field-fixing coset the three basis changes are
identities. Only coefficient conjugation and relabelling occur. -/
theorem coordinateCoefficientTransport_over_quadratic (ρ : L ≃ₐ[K] L) (v : SplitModule L) :
    coordinateCoefficientTransport (ρ.restrictScalars ℚ).toRingEquiv (embeddingPerm τ ρ)
      (fun _ => 1) v = sectorGaloisAction τ ρ v := by
  have hOne : tensorMatrix (fun _ => (1 : Matrix (Fin 2) (Fin 2) L)) = 1 := by
    ext x y
    by_cases eq : x = y
    · subst y
      simp [tensorMatrix]
    · have hn : ∃ j, x j ≠ y j := by
        by_contra! h
        exact eq (funext h)
      obtain ⟨j, hj⟩ := hn
      rw [Matrix.one_apply_ne eq]
      change (∏ i, (1 : Matrix (Fin 2) (Fin 2) L) (x i) (y i)) = 0
      exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)
  unfold coordinateCoefficientTransport
  simp only [Units.val_one, hOne, Matrix.one_mulVec]
  rfl

/-- An automorphism of the splitting field over ℚ lies in one of the two
quadratic cosets. The cardinality of the actual embeddings of `K` is two. -/
theorem quadratic_coefficient_coset (hExt : finrank ℚ K = 2) (σ t : L ≃ₐ[ℚ] L)
    (hg : g ≠ 1) (ht : ∀ x : K, t (algebraMap K L x) = algebraMap K L (g x)) :
    (∃ ρ : L ≃ₐ[K] L, ρ.restrictScalars ℚ = σ) ∨
      (∃ ρ : L ≃ₐ[K] L, (ρ.restrictScalars ℚ).trans t = σ) := by
  classical
  let e := IsScalarTower.toAlgHom ℚ K L
  let eg := e.comp g.toAlgHom
  have hn : e ≠ eg := by
    intro h
    apply hg
    ext x
    have hx : e x = e (g x) := congrArg (fun m : K →ₐ[ℚ] L => m x) h
    exact e.injective hx.symm
  let f (b : Bool) : K →ₐ[ℚ] L := if b then eg else e
  have hf : Function.Injective f := by
    intro b c h
    cases b <;> cases c <;> simp_all [f]
  have hcard : Fintype.card Bool = Fintype.card (K →ₐ[ℚ] L) := by
    rw [AlgHom.card ℚ K L, hExt]
    decide
  obtain ⟨b,hb⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf,hcard⟩).2 (σ.toAlgHom.comp e)
  cases b with
  | false =>
    have h (x : K) : σ (algebraMap K L x) = algebraMap K L x :=
      (congrArg (fun m : K →ₐ[ℚ] L => m x) hb).symm
    let ρ : L ≃ₐ[K] L := { __ := σ.toRingEquiv, commutes' := h }
    exact Or.inl ⟨ρ, by ext x; rfl⟩
  | true =>
    have h (x : K) : σ (algebraMap K L x) = t (algebraMap K L x) :=
      (congrArg (fun m : K →ₐ[ℚ] L => m x) hb).symm.trans (ht x).symm
    have hc (x : K) : t.symm (σ (algebraMap K L x)) = algebraMap K L x := by
      rw [h, t.symm_apply_apply]
    let ρ : L ≃ₐ[K] L := { __ := (σ.trans t.symm).toRingEquiv, commutes' := hc }
    refine Or.inr ⟨ρ, ?_⟩
    ext x
    exact t.apply_symm_apply (σ x)

omit [IsScalarTower ℚ K E] in
/-- Every coefficient automorphism in the absolute split word space is
accounted for by the two cosets. The permutation on the cubic labels is
identified by its action on every embedded element of the real field. -/
theorem rationalWordEquiv_coordinate_transport {F : Type*} [Field F] [Algebra ℚ F] [Algebra F E]
    (labels : Fin 3 ≃ (F →ₐ[ℚ] L)) (hLabels : ∀ i x, labels i x = τ i (algebraMap F E x))
    (t σ : L ≃ₐ[ℚ] L) (hg : g ≠ 1)
    (ht : ∀ x : K, t (algebraMap K L x) = algebraMap K L (g x))
    (htFix : ∀ i (x : F), t (labels i x) = labels i x)
    (B : Fin 3 → L) (hB : ∀ j, B j ≠ 0) (n : L) (hn : n ≠ 0)
    (hNorm : ∀ (w : TensorModule K E), quadraticOperator t.toRingEquiv B (sectorCoordinates τ w) =
      n • sectorCoordinates τ (J w)) :
    ∃ (π : Equiv.Perm (Fin 3)) (G : Fin 3 → (Matrix (Fin 2) (Fin 2) L)ˣ) (c : L),
      (∀ i (x : F), labels (π i) x = σ (labels i x)) ∧ c ≠ 0 ∧
      ∀ x, rationalWordEquiv g J hJ hK a ha hga τ hE (coefficientConjugate g J σ x) =
        c • coordinateCoefficientTransport σ.toRingEquiv π G (rationalWordEquiv g J hJ hK a ha hga τ hE x) := by
  rcases quadratic_coefficient_coset g hK σ t hg ht with ⟨ρ,rfl⟩ | ⟨ρ,rfl⟩
  · refine ⟨embeddingPerm τ ρ, fun _ => 1, 1, ?_, one_ne_zero, ?_⟩
    · intro i x
      simp only [hLabels]
      exact (embeddingPerm_apply τ ρ i _).symm
    · intro x
      rw [rationalWordEquiv_conjugate_over_quadratic, coordinateCoefficientTransport_over_quadratic, one_smul]
  · refine ⟨embeddingPerm τ ρ, fun j => secondGeneratorUnit (B j) (hB j), n⁻¹, ?_, inv_ne_zero hn, ?_⟩
    · intro i x
      have h : ρ (labels i x) = labels (embeddingPerm τ ρ i) x := by
        simp only [hLabels]
        exact embeddingPerm_apply τ ρ i _
      change labels (embeddingPerm τ ρ i) x = t (ρ (labels i x))
      rw [h, htFix]
    · intro x
      rw [rationalWordEquiv_conjugate_other_coset g J hJ hK a ha hga τ hE ρ t B n hn hNorm,
        coordinateCoefficientTransport_other_coset]

omit [IsScalarTower ℚ K E] [IsScalarTower ℚ K L] [FiniteDimensional ℚ K] [FiniteDimensional K E]
  [Algebra.IsSeparable K E] [IsAlgClosed L] in
/-- Normalize the original cyclic quaternion tensor conjugation by the
inverse of a nonzero norm witness. The exact second-coset formula of the
global rational model has the corresponding unnormalized scalar. -/
theorem normalized_quaternion_coordinate_formula (s : E ≃ₐ[ℚ] E) (t : L ≃ₐ[ℚ] L)
    (hs : ∀ x : K, s (algebraMap K E x) = algebraMap K E (g x))
    (ht : ∀ x : K, t (algebraMap K L x) = algebraMap K L (g x))
    (hτ : ∀ i x, τ i (s x) = t (τ i x)) (b : E) (hb : b ≠ 0) (n : K)
    (hn : algebraMap K L n = τ 0 b * τ 1 b * τ 2 b) (z : K) (hz : z ≠ 0)
    (w : TensorModule K E) :
    quadraticOperator t.toRingEquiv (fun j => τ j b) (sectorCoordinates τ w) =
      algebraMap K L z • sectorCoordinates τ ((z⁻¹ • conjugateTensor g s hs b n) w) := by
  unfold quadraticOperator
  rw [← sectorCoordinates_conjugateTensor τ g s t.toRingEquiv hs (fun x => (ht x).symm) hτ b hb n hn w]
  let v := conjugateTensor g s hs b n w
  change (sectorCoordinateMap τ) v = algebraMap K L z • (sectorCoordinateMap τ) (z⁻¹ • v)
  rw [map_smul, ← IsScalarTower.algebraMap_smul L (z⁻¹), smul_smul, ← map_mul, mul_inv_cancel₀ hz, map_one, one_smul]

#print axioms rationalWordEquiv
#print axioms rationalWordEquiv_conjugate_over_quadratic
#print axioms rationalWordEquiv_conjugate_other_coset
#print axioms coordinateCoefficientTransport_other_coset
#print axioms coordinateCoefficientTransport_over_quadratic
#print axioms quadratic_coefficient_coset
#print axioms rationalWordEquiv_coordinate_transport
#print axioms normalized_quaternion_coordinate_formula

end

end Mumford.QuaternionMatrixDescent
