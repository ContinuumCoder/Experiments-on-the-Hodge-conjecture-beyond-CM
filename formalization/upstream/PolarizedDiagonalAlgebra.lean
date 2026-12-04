import MumfordUpstream.PolarizedHodgeAdjoint
import Mumford.ComplexMatrixRationalForm
import Mumford.SplitComplexCharacters

/-! # Polarized endomorphisms of a rationally split diagonal algebra -/

namespace Mumford.HodgeCircle

open Matrix Module OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM
open Mumford.ComplexMatrixRationalForm Mumford.SplitComplexCharacters
open scoped TensorProduct

noncomputable section

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {U ι ω : Type*} [AddCommGroup U] [Module ℚ U] [Fintype ι] [DecidableEq ι]
  [Fintype ω] [DecidableEq ω]

/-- The natural faithful representation of rational matrices in the
original rational cohomology basis. -/
def rationalMatrixAction (b₀ : Basis ι ℚ U) (D : Subalgebra ℂ (Matrix ι ι ℂ)) :
    rationalMatrixAlgebra D →ₐ[ℚ] Module.End ℚ U :=
  (LinearMap.toMatrixAlgEquiv b₀).symm.toAlgHom.comp (rationalMatrixAlgebra D).val

theorem rationalMatrixAction_injective (b₀ : Basis ι ℚ U) (D : Subalgebra ℂ (Matrix ι ι ℂ)) :
    Function.Injective (rationalMatrixAction b₀ D) :=
  (LinearMap.toMatrixAlgEquiv b₀).symm.injective.comp Subtype.val_injective

theorem matrix_baseChange (b₀ : Basis ι ℚ U) (T : Module.End ℚ U) :
    LinearMap.toMatrixAlgEquiv (b₀.baseChange ℂ) (T.baseChange ℂ) =
      (algebraMap ℚ ℂ).mapMatrix (LinearMap.toMatrixAlgEquiv b₀ T) := by
  ext i j
  simp [LinearMap.toMatrixAlgEquiv_apply, Basis.baseChange_apply, LinearMap.baseChange_tmul,
    Basis.baseChange_repr_tmul, Algebra.smul_def]

private def diagHom : (ω → ℂ) →ₐ[ℂ] Matrix ω ω ℂ where
  toFun := Matrix.diagonal
  map_one' := rfl
  map_mul' x y := (Matrix.diagonal_mul_diagonal x y).symm
  map_zero' := by simp
  map_add' x y := (Matrix.diagonal_add x y).symm
  commutes' c := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.algebraMap_matrix_apply, h]

private theorem exists_diagonalCoordinates (M : Matrix ι ι ℂ ≃ₐ[ℂ] Matrix ω ω ℂ)
    (D : Subalgebra ℂ (Matrix ι ι ℂ))
    (hDiag : ∀ X : Matrix ι ι ℂ, X ∈ D ↔ M X = Matrix.diagonal (fun j => M X j j)) :
    ∃ e : D ≃ₐ[ℂ] (ω → ℂ), ∀ (X : D) j, e X j = M X.val j j := by
  have hmem (x : ω → ℂ) : M.symm (Matrix.diagonal x) ∈ D := by
    apply (hDiag _).2
    rw [M.apply_symm_apply]
    simp
  let f₀ : (ω → ℂ) →ₐ[ℂ] Matrix ι ι ℂ := M.symm.toAlgHom.comp (diagHom (ω := ω))
  let f : (ω → ℂ) →ₐ[ℂ] D := f₀.codRestrict D hmem
  have hi : Function.Injective f := by
    intro x y h
    have he : Matrix.diagonal x = Matrix.diagonal y := M.symm.injective (congrArg Subtype.val h)
    funext j
    simpa using congrArg (fun A : Matrix ω ω ℂ => A j j) he
  have hs : Function.Surjective f := by
    intro X
    refine ⟨fun j => M X.val j j, ?_⟩
    apply Subtype.ext
    apply M.injective
    change M (M.symm (Matrix.diagonal (fun j => M X.val j j))) = M X.val
    rw [M.apply_symm_apply]
    exact ((hDiag X.val).1 X.property).symm
  let e₀ := AlgEquiv.ofBijective f ⟨hi, hs⟩
  refine ⟨e₀.symm, fun X j => ?_⟩
  obtain ⟨x, rfl⟩ := e₀.surjective X
  rw [e₀.symm_apply_apply]
  change x j = M (M.symm (Matrix.diagonal x)) j j
  rw [M.apply_symm_apply, Matrix.diagonal_apply_eq]

/-- The algebra of matrices diagonal in the given complex basis has
the actual independent eigencoordinates as its algebra isomorphism. -/
def diagonalCoordinates (b₀ : Basis ι ℚ U) (d : Basis ω ℂ (Complexification U))
    (D : Subalgebra ℂ (Matrix ι ι ℂ))
    (hDiag : ∀ X : Matrix ι ι ℂ, X ∈ D ↔
      let M := (LinearMap.toMatrixAlgEquiv (b₀.baseChange ℂ)).symm.trans (LinearMap.toMatrixAlgEquiv d)
      M X = Matrix.diagonal (fun j => M X j j)) : D ≃ₐ[ℂ] (ω → ℂ) :=
  Classical.choose (exists_diagonalCoordinates _ D hDiag)

private theorem diagonalCoordinates_apply (b₀ : Basis ι ℚ U) (d : Basis ω ℂ (Complexification U))
    (D : Subalgebra ℂ (Matrix ι ι ℂ)) (hDiag) (X : D) (j : ω) :
    diagonalCoordinates b₀ d D hDiag X j =
      ((LinearMap.toMatrixAlgEquiv (b₀.baseChange ℂ)).symm.trans (LinearMap.toMatrixAlgEquiv d)) X.val j j :=
  Classical.choose_spec (exists_diagonalCoordinates _ D hDiag) X j

private theorem rationalMatrixAction_eigen (b₀ : Basis ι ℚ U) (d : Basis ω ℂ (Complexification U))
    (D : Subalgebra ℂ (Matrix ι ι ℂ)) (hDiag) (a : rationalMatrixAlgebra D) (j : ω) :
    (rationalMatrixAction b₀ D a).baseChange ℂ (d j) =
      diagonalCoordinates b₀ d D hDiag (rationalMatrixInclusion D a) j • d j := by
  let X := rationalMatrixInclusion D a
  let M := (LinearMap.toMatrixAlgEquiv (b₀.baseChange ℂ)).symm.trans (LinearMap.toMatrixAlgEquiv d)
  have hX : LinearMap.toMatrixAlgEquiv (b₀.baseChange ℂ) ((rationalMatrixAction b₀ D a).baseChange ℂ) = X.val := by
    rw [matrix_baseChange]
    change (algebraMap ℚ ℂ).mapMatrix ((LinearMap.toMatrixAlgEquiv b₀)
      ((LinearMap.toMatrixAlgEquiv b₀).symm a.val)) = _
    rw [AlgEquiv.apply_symm_apply]
    rfl
  have hX' : LinearMap.toMatrixAlgEquiv d ((rationalMatrixAction b₀ D a).baseChange ℂ) = M X.val := by
    change LinearMap.toMatrixAlgEquiv d _ = LinearMap.toMatrixAlgEquiv d ((LinearMap.toMatrixAlgEquiv (b₀.baseChange ℂ)).symm _)
    rw [← hX, AlgEquiv.symm_apply_apply]
  apply d.repr.injective
  ext k
  have hDiag' := congrArg (fun A : Matrix ω ω ℂ => A k j) ((hDiag X.val).1 X.property)
  rw [← LinearMap.toMatrixAlgEquiv_apply, hX', hDiag', map_smul, Basis.repr_self, diagonalCoordinates_apply]
  by_cases h : k = j
  · subst k
    simp
    rfl
  · simp [h, Finsupp.single_eq_of_ne h]

private theorem vector_line_of_eigenvalues (b₀ : Basis ι ℚ U) (d : Basis ω ℂ (Complexification U))
    (D : Subalgebra ℂ (Matrix ι ι ℂ)) (hDiag)
    (β : (ℂ ⊗[ℚ] rationalMatrixAlgebra D) ≃ₐ[ℂ] (ω → ℂ))
    (hβ : ∀ a, β ((1 : ℂ) ⊗ₜ[ℚ] a) = diagonalCoordinates b₀ d D hDiag (rationalMatrixInclusion D a))
    (j : ω) (v : Complexification U)
    (hv : ∀ a, (rationalMatrixAction b₀ D a).baseChange ℂ v = (β ((1 : ℂ) ⊗ₜ[ℚ] a) j) • v) :
    ∃ c : ℂ, v = c • d j := by
  have hCoeff (a : rationalMatrixAlgebra D) (k : ω) :
      d.repr ((rationalMatrixAction b₀ D a).baseChange ℂ v) k =
        β ((1 : ℂ) ⊗ₜ[ℚ] a) k * d.repr v k := by
    conv_lhs => rw [← d.sum_repr v]
    simp only [map_sum, map_smul, rationalMatrixAction_eigen b₀ d D hDiag, ← hβ,
      Finsupp.finsetSum_apply, Finsupp.smul_apply, Basis.repr_self, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp [mul_comm]
    · intro i _ hi
      simp [Finsupp.single_eq_of_ne (Ne.symm hi)]
    · simp
  have hz (k : ω) (hk : k ≠ j) : d.repr v k = 0 := by
    obtain ⟨a, ha⟩ := exists_separating_coordinate β k j hk
    have h := hCoeff a k
    rw [hv a, map_smul, Finsupp.smul_apply, smul_eq_mul] at h
    have hf : (β ((1 : ℂ) ⊗ₜ[ℚ] a) k - β ((1 : ℂ) ⊗ₜ[ℚ] a) j) * d.repr v k = 0 := by
      rw [sub_mul, sub_eq_zero, h]
    exact (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr ha)
  refine ⟨d.repr v j, ?_⟩
  apply d.repr.injective
  ext k
  rw [map_smul, Basis.repr_self, Finsupp.smul_apply, smul_eq_mul]
  by_cases h : k = j
  · subst k
    simp
  · simp [hz k h, Finsupp.single_eq_of_ne h]

/-- In a definite Hodge-typed diagonal basis the rational matrix algebra
has a complex splitting with no real character. -/
theorem exists_nonrealDiagonalSplitting
    (H : WeightOneHodgeStructure U) (b₀ : Basis ι ℚ U) (d : Basis ω ℂ (Complexification U)) (ε : ω → Bool)
    (hTyped : ∀ j, d j ∈ H.signSubspace (ε j))
    (D : Subalgebra ℂ (Matrix ι ι ℂ)) (hDiag)
    (hD : ∀ (σ : ℂ ≃ₐ[ℚ] ℂ) (X : Matrix ι ι ℂ), X ∈ D → σ.toRingHom.mapMatrix X ∈ D) :
    ∃ β : (ℂ ⊗[ℚ] rationalMatrixAlgebra D) ≃ₐ[ℂ] (ω → ℂ),
      (∀ a, β ((1 : ℂ) ⊗ₜ[ℚ] a) = diagonalCoordinates b₀ d D hDiag (rationalMatrixInclusion D a)) ∧
      ∀ φ : rationalMatrixAlgebra D →ₐ[ℚ] ℂ, ¬ ∀ a, star (φ a) = φ a := by
  obtain ⟨e, he⟩ := exists_rationalMatrixAlgebra_baseChange D hD
  let β := e.trans (diagonalCoordinates b₀ d D hDiag)
  have hβ (a : rationalMatrixAlgebra D) : β ((1 : ℂ) ⊗ₜ[ℚ] a) =
      diagonalCoordinates b₀ d D hDiag (rationalMatrixInclusion D a) := by simp [β, he]
  refine ⟨β, hβ, fun φ h => ?_⟩
  obtain ⟨j, hj⟩ := character_eq_coordinate β φ
  let v := coefficientConjugation U (d j)
  have hv (a : rationalMatrixAlgebra D) : (rationalMatrixAction b₀ D a).baseChange ℂ v =
      β ((1 : ℂ) ⊗ₜ[ℚ] a) j • v := by
    change (rationalMatrixAction b₀ D a).baseChange ℂ (coefficientConjugation U (d j)) = _
    rw [baseChange_coefficientConjugation, rationalMatrixAction_eigen b₀ d D hDiag, ← hβ,
      coefficientConjugation_smul, ← hj, h]
  obtain ⟨c, hc⟩ := vector_line_of_eigenvalues b₀ d D hDiag β hβ j v hv
  have hs : v ∈ H.signSubspace (ε j) := by rw [hc]; exact Submodule.smul_mem _ _ (hTyped j)
  have ht := hTyped j
  have hbot : v = 0 := by
    cases hE : ε j
    · rw [hE] at ht hs
      change d j ∈ H.antiholomorphic at ht
      change v ∈ H.antiholomorphic at hs
      have hv' : v ∈ H.holomorphic := (H.conjugate_mem _).mp (by simpa [v] using ht)
      have he : v ∈ H.holomorphic ⊓ H.antiholomorphic := ⟨hv', hs⟩
      simpa only [H.complementary.inf_eq_bot, Submodule.mem_bot] using he
    · rw [hE] at ht hs
      change d j ∈ H.holomorphic at ht
      change v ∈ H.holomorphic at hs
      have hv' : v ∈ H.antiholomorphic := (H.conjugate_mem _).mpr ht
      have he : v ∈ H.holomorphic ⊓ H.antiholomorphic := ⟨hs, hv'⟩
      simpa only [H.complementary.inf_eq_bot, Submodule.mem_bot] using he
  have hz := congrArg (coefficientConjugation U) hbot
  exact d.ne_zero j (by simpa [v] using hz)

#print axioms exists_nonrealDiagonalSplitting

/-- Diagonal operators in a basis made of vectors of definite Hodge
types preserve the actual rational Hodge structure. -/
theorem rationalMatrixAction_isHodgeMap
    (H : WeightOneHodgeStructure U) (b₀ : Basis ι ℚ U) (d : Basis ω ℂ (Complexification U)) (ε : ω → Bool)
    (hTyped : ∀ j, d j ∈ H.signSubspace (ε j))
    (D : Subalgebra ℂ (Matrix ι ι ℂ))
    (hDiag : ∀ X : Matrix ι ι ℂ, X ∈ D ↔
      let M := (LinearMap.toMatrixAlgEquiv (b₀.baseChange ℂ)).symm.trans (LinearMap.toMatrixAlgEquiv d)
      M X = Matrix.diagonal (fun j => M X j j)) (a : rationalMatrixAlgebra D) :
    IsHodgeMap H H (rationalMatrixAction b₀ D a) := by
  let f := (rationalMatrixAction b₀ D a).baseChange ℂ
  let p := H.antiholomorphic.projection H.holomorphic H.complementary.symm
  have hcomm : p.comp f = f.comp p := by
    apply d.ext
    intro j
    simp only [LinearMap.comp_apply]
    change p (f (d j)) = f (p (d j))
    rw [show f (d j) = _ from rationalMatrixAction_eigen b₀ d D hDiag a j, map_smul]
    have ht := hTyped j
    cases he : ε j
    · rw [he] at ht
      change d j ∈ H.antiholomorphic at ht
      rw [Submodule.projection_apply_of_mem_left _ ht]
      exact (rationalMatrixAction_eigen b₀ d D hDiag a j).symm
    · rw [he] at ht
      change d j ∈ H.holomorphic at ht
      rw [Submodule.projection_apply_of_mem_right _ ht, smul_zero, map_zero]
  intro x hx
  apply (Submodule.projection_apply_eq_zero_iff H.complementary.symm).mp
  change p (f x) = 0
  have h := LinearMap.congr_fun hcomm x
  change p (f x) = f (p x) at h
  rw [h, Submodule.projection_apply_of_mem_right _ hx, map_zero]

/-- Adjoint stability of the rational form descends ordinary coefficient
conjugation in the same Hodge-typed complex diagonal coordinates. -/
theorem diagonalSplitting_conjugation
    (H : WeightOneHodgeStructure U) (P : CM.Polarization.WeightOnePolarization H)
    (b₀ : Basis ι ℚ U) (d : Basis ω ℂ (Complexification U)) (ε : ω → Bool)
    (hTyped : ∀ j, d j ∈ H.signSubspace (ε j))
    (D : Subalgebra ℂ (Matrix ι ι ℂ)) (hDiag)
    (hAdj : ∀ a : rationalMatrixAlgebra D, ∃ a' : rationalMatrixAlgebra D,
      rationalMatrixAction b₀ D a' = polarizationAdjoint P (rationalMatrixAction b₀ D a)) :
    ∀ a : rationalMatrixAlgebra D, ∃ a' : rationalMatrixAlgebra D, ∀ j,
      diagonalCoordinates b₀ d D hDiag (rationalMatrixInclusion D a') j =
        star (diagonalCoordinates b₀ d D hDiag (rationalMatrixInclusion D a) j) := by
  intro a
  obtain ⟨a', ha'⟩ := hAdj a
  refine ⟨a', fun j => ?_⟩
  have ha := rationalMatrixAction_eigen b₀ d D hDiag a j
  have hb := rationalMatrixAction_eigen b₀ d D hDiag a' j
  rw [ha'] at hb
  have h := polarizationAdjoint_eigenvalue_conjugate P (rationalMatrixAction b₀ D a)
    (ε j) (d j) (hTyped j) (d.ne_zero j) _ _ ha hb
  simpa using (congrArg star h).symm

#print axioms rationalMatrixAction_isHodgeMap
#print axioms diagonalSplitting_conjugation

end

end Mumford.HodgeCircle
