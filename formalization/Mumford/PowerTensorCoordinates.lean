import Mumford.BalancedInvariants
import Mumford.ExteriorTensor
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! # Tensor coordinates on a power of the standard representation

The index of a word in an even tensor power records the factor of the
abelian power in each slot, and the two groups of standard basis words.
The latter are row and column indices for the balanced tensor model.
-/

namespace Mumford.PowerTensorCoordinates

noncomputable section

open Module Mumford.SlotInvariants Mumford.BalancedInvariants
open Matrix
open scoped TensorProduct

abbrev FactorWord := Fin 3 → Fin 2
abbrev BalancedWord (p : ℕ) := SplitWord (Fin 3) (Fin p)
abbrev SlotFactors (ι : Type*) (p : ℕ) := Fin (p + p) → ι

def splitIndices (ι : Type*) (p : ℕ) :
    (SlotFactors ι p × BalancedWord p × BalancedWord p) ≃ (Fin (p + p) → ι × FactorWord) where
  toFun w j := (w.1 j, Fin.addCases (fun k l => w.2.1 l k) (fun k l => w.2.2 l k) j)
  invFun w := (fun j => (w j).1, fun l k => (w (Fin.castAdd p k)).2 l, fun l k => (w (Fin.natAdd p k)).2 l)
  left_inv w := by
    rcases w with ⟨a, b, c⟩
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · funext l k
        simp only [Fin.addCases_left]
      · funext l k
        simp only [Fin.addCases_right]
  right_inv w := by
    funext j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · apply Prod.ext
      · rfl
      · simp only [Fin.addCases_left]
    · apply Prod.ext
      · rfl
      · simp only [Fin.addCases_right]

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]

def balancedCoordinates (p : ℕ) (b : Basis (ι × FactorWord) K V) :
    (⨂[K]^(p + p) V) ≃ₗ[K] (SlotFactors ι p → SplitSquare K (Fin 3) (Fin p)) :=
  (((Basis.piTensorProduct (fun _ : Fin (p + p) => b)).reindex (splitIndices ι p).symm).equivFun).trans {
    toFun := fun f a x y => f (a, x, y)
    invFun := fun f a => f a.1 a.2.1 a.2.2
    left_inv := by intro f; rfl
    right_inv := by intro f; rfl
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

/-- The ordinary pure tensor coefficient is unchanged by separating the
two halves and the factor indices. -/
theorem balancedCoordinates_tprod (p : ℕ) (b : Basis (ι × FactorWord) K V) (v : Fin (p + p) → V)
    (a : SlotFactors ι p) (x y : BalancedWord p) :
    balancedCoordinates p b (PiTensorProduct.tprod K v) a x y =
      ∏ j, b.repr (v j) ((splitIndices ι p) (a, x, y) j) := by
  change ((Basis.piTensorProduct (fun _ : Fin (p + p) => b)).reindex (splitIndices ι p).symm).repr
    (PiTensorProduct.tprod K v) (a, x, y) = _
  rw [Basis.repr_reindex_apply, Equiv.symm_symm, Basis.piTensorProduct_repr_tprod_apply]

private def wordMatrix (M : Fin 3 → Matrix (Fin 2) (Fin 2) K) : Matrix FactorWord FactorWord K :=
  fun x y => ∏ l, M l (x l) (y l)

/-- In the chosen basis each copy of the standard carries the same three
independent factors of the Hodge action. -/
def factorwiseAction [DecidableEq ι] (b : Basis (ι × FactorWord) K V)
    (M : Fin 3 → Matrix (Fin 2) (Fin 2) K) : Module.End K V :=
  b.equivFun.symm.conj (Matrix.of fun x y : ι × FactorWord =>
    if x.1 = y.1 then wordMatrix M x.2 y.2 else 0).mulVecLin

theorem factorwiseAction_repr [DecidableEq ι] (b : Basis (ι × FactorWord) K V)
    (M : Fin 3 → Matrix (Fin 2) (Fin 2) K) (v : V) (i : ι) (x : FactorWord) :
    b.repr (factorwiseAction b M v) (i, x) = ∑ y : FactorWord, wordMatrix M x y * b.repr v (i, y) := by
  change b.equivFun (factorwiseAction b M v) (i, x) = _
  rw [factorwiseAction, LinearEquiv.conj_apply]
  change b.equivFun (b.equivFun.symm _) (i, x) = _
  rw [LinearEquiv.apply_symm_apply]
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

private theorem wordMatrix_one : wordMatrix (fun _ => (1 : Matrix (Fin 2) (Fin 2) K)) = 1 := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [wordMatrix]
  · have he : ∃ i, x i ≠ y i := by
      by_contra! hc
      exact h (funext hc)
    obtain ⟨i, hi⟩ := he
    rw [Matrix.one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

private theorem wordMatrix_mul (M N : Fin 3 → Matrix (Fin 2) (Fin 2) K) :
    wordMatrix (fun i => M i * N i) = wordMatrix M * wordMatrix N := by
  ext x y
  simp only [wordMatrix, Matrix.mul_apply, Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.prod_mul_distrib]

theorem factorwiseAction_one [DecidableEq ι] (b : Basis (ι × FactorWord) K V) :
    factorwiseAction b (fun _ => (1 : Matrix (Fin 2) (Fin 2) K)) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  apply b.repr.injective
  ext ⟨i, x⟩
  rw [factorwiseAction_repr, wordMatrix_one, LinearMap.id_apply]
  simp [Matrix.one_apply, Finset.sum_ite_eq']

theorem factorwiseAction_mul [DecidableEq ι] (b : Basis (ι × FactorWord) K V)
    (M N : Fin 3 → Matrix (Fin 2) (Fin 2) K) :
    factorwiseAction b (fun i => M i * N i) = (factorwiseAction b M).comp (factorwiseAction b N) := by
  apply LinearMap.ext
  intro v
  apply b.repr.injective
  ext ⟨i, x⟩
  rw [factorwiseAction_repr, wordMatrix_mul, LinearMap.comp_apply, factorwiseAction_repr]
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, factorwiseAction_repr, mul_assoc]
  exact Finset.sum_comm

theorem factorwiseAction_diagonal_basis [DecidableEq ι] (b : Basis (ι × FactorWord) K V)
    (d : Fin 3 → Fin 2 → K) (i : ι) (x : FactorWord) :
    factorwiseAction b (fun l => Matrix.diagonal (d l)) (b (i, x)) =
      (∏ l, d l (x l)) • b (i, x) := by
  apply b.repr.injective
  ext ⟨j, y⟩
  rw [factorwiseAction_repr, map_smul]
  simp only [Finsupp.smul_apply, Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  by_cases hi : i = j
  · subst j
    simp only [Prod.mk.injEq, true_and]
    rw [Finset.sum_eq_single x]
    · rw [if_pos rfl, mul_one]
      by_cases hy : x = y
      · subst y
        simp [wordMatrix]
      · rw [if_neg hy, mul_zero]
        have he : ∃ l, x l ≠ y l := by
          by_contra! hc
          exact hy (funext hc)
        obtain ⟨l, hl⟩ := he
        exact Finset.prod_eq_zero (Finset.mem_univ l) (Matrix.diagonal_apply_ne _ (Ne.symm hl))
    · intro z _ hz
      rw [if_neg (Ne.symm hz), mul_zero]
    · simp
  · have hneq : ∀ z : FactorWord, (i, x) ≠ (j, z) := fun _ e => hi (congrArg Prod.fst e)
    simp [hneq]

open scoped MatrixGroups in
/-- The actual action on the chosen degree-one basis is a representation
of the three split standard groups by linear automorphisms. -/
def tensorStandardRepresentation [DecidableEq ι] (b : Basis (ι × FactorWord) K V) :
    (Fin 3 → SL(2, K)) →* (V ≃ₗ[K] V) where
  toFun g := {
    toLinearMap := factorwiseAction b (fun i => (g i).val)
    invFun := factorwiseAction b (fun i => ((g i)⁻¹).val)
    left_inv v := by
      change factorwiseAction b (fun i => ((g i)⁻¹).val) (factorwiseAction b (fun i => (g i).val) v) = v
      have h : (factorwiseAction b (fun i => ((g i)⁻¹).val)).comp (factorwiseAction b fun i => (g i).val) =
          LinearMap.id := by
        rw [← factorwiseAction_mul]
        have h' : (fun i => ((g i)⁻¹).val * (g i).val) = fun _ : Fin 3 => 1 := by
          funext i
          change ((g i)⁻¹ * g i).val = 1
          rw [inv_mul_cancel]
          rfl
        rw [h', factorwiseAction_one]
      exact LinearMap.congr_fun h v
    right_inv v := by
      change factorwiseAction b (fun i => (g i).val) (factorwiseAction b (fun i => ((g i)⁻¹).val) v) = v
      have h : (factorwiseAction b (fun i => (g i).val)).comp (factorwiseAction b fun i => ((g i)⁻¹).val) =
          LinearMap.id := by
        rw [← factorwiseAction_mul]
        have h' : (fun i => (g i).val * ((g i)⁻¹).val) = fun _ : Fin 3 => 1 := by
          funext i
          change (g i * (g i)⁻¹).val = 1
          rw [mul_inv_cancel]
          rfl
        rw [h', factorwiseAction_one]
      exact LinearMap.congr_fun h v }
  map_one' := by
    apply LinearEquiv.ext
    intro v
    exact LinearMap.congr_fun (factorwiseAction_one b) v
  map_mul' g h := by
    apply LinearEquiv.ext
    intro v
    exact LinearMap.congr_fun (factorwiseAction_mul b (fun i => (g i).val) (fun i => (h i).val)) v

private def splitWords (p : ℕ) : (BalancedWord p × BalancedWord p) ≃ (Fin (p + p) → FactorWord) where
  toFun w := Fin.addCases (fun k l => w.1 l k) (fun k l => w.2 l k)
  invFun w := (fun l k => w (Fin.castAdd p k) l, fun l k => w (Fin.natAdd p k) l)
  left_inv w := by
    rcases w with ⟨a, b⟩
    apply Prod.ext
    · funext l k
      simp only [Fin.addCases_left]
    · funext l k
      simp only [Fin.addCases_right]
  right_inv w := by
    funext j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [Fin.addCases_left]
    · simp only [Fin.addCases_right]

private theorem product_wordMatrix (p : ℕ) (M : Fin 3 → Matrix (Fin 2) (Fin 2) K)
    (x y u v : BalancedWord p) :
    (∏ j, wordMatrix M (splitWords p (x, y) j) (splitWords p (u, v) j)) =
      tensorPower (I := Fin p) M x u * tensorPower (I := Fin p) M y v := by
  rw [Fin.prod_univ_add]
  simp only [splitWords, Equiv.coe_fn_mk, Fin.addCases_left, Fin.addCases_right, wordMatrix, tensorPower]
  rw [Finset.prod_comm, Finset.prod_comm (s := (Finset.univ : Finset (Fin p)))]

private theorem balancedCoordinates_map_tprod [DecidableEq ι] (p : ℕ) (b : Basis (ι × FactorWord) K V)
    (M : Fin 3 → Matrix (Fin 2) (Fin 2) K) (v : Fin (p + p) → V)
    (a : SlotFactors ι p) (x y : BalancedWord p) :
    balancedCoordinates p b (PiTensorProduct.tprod K (fun j => factorwiseAction b M (v j))) a x y =
      (tensorPower (I := Fin p) M * balancedCoordinates p b (PiTensorProduct.tprod K v) a *
        (tensorPower (I := Fin p) M).transpose) x y := by
  have hr (u w : BalancedWord p) (j : Fin (p + p)) : splitIndices ι p (a, u, w) j =
      (a j, splitWords p (u, w) j) := rfl
  simp only [balancedCoordinates_tprod, factorwiseAction_repr, hr, Fintype.prod_sum, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  let g (uv : BalancedWord p × BalancedWord p) :=
    (tensorPower (I := Fin p) M x uv.1 * ∏ j, b.repr (v j) (a j, splitWords p uv j)) *
      tensorPower (I := Fin p) M y uv.2
  calc
    _ = ∑ uv, g uv := by
      refine Fintype.sum_equiv (splitWords p).symm _ _ fun f => ?_
      obtain ⟨⟨u, w⟩, rfl⟩ := (splitWords p).surjective f
      simp only [Equiv.symm_apply_apply, Finset.prod_mul_distrib, g]
      rw [product_wordMatrix]
      ring
    _ = _ := Fintype.sum_prod_type g

theorem balancedCoordinates_action [DecidableEq ι] (p : ℕ) (b : Basis (ι × FactorWord) K V)
    (M : Fin 3 → Matrix (Fin 2) (Fin 2) K) (z : ⨂[K]^(p + p) V) (a : SlotFactors ι p) :
    balancedCoordinates p b (PiTensorProduct.map (fun _ : Fin (p + p) => factorwiseAction b M) z) a =
      tensorPower (I := Fin p) M * balancedCoordinates p b z a * (tensorPower (I := Fin p) M).transpose := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    simp only [map_smul, Pi.smul_apply, PiTensorProduct.map_tprod, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg (fun t => r • t) (Matrix.ext (balancedCoordinates_map_tprod p b M v a))
  | add x y hx hy => simp [hx, hy, Matrix.mul_add, Matrix.add_mul]

/-- If the actual split action fixes a tensor, each coordinate matrix
belongs to the balanced invariant subspace used in §4. -/
theorem balancedCoordinates_fixed [DecidableEq ι] (p : ℕ) (b : Basis (ι × FactorWord) K V)
    (z : ⨂[K]^(p + p) V)
    (hfixed : ∀ M : Fin 3 → Matrix (Fin 2) (Fin 2) K, (∀ l, (M l).det = 1) →
      PiTensorProduct.map (fun _ : Fin (p + p) => factorwiseAction b M) z = z)
    (a : SlotFactors ι p) (M : Fin 3 → Matrix (Fin 2) (Fin 2) K) (hM : ∀ l, (M l).det = 1) :
    (tensorPower (I := Fin p) M).transpose * balancedCoordinates p b z a * tensorPower (I := Fin p) M =
      balancedCoordinates p b z a := by
  let Mt := fun l => (M l).transpose
  have he : tensorPower (I := Fin p) Mt = (tensorPower M).transpose := by
    ext x y
    rfl
  have h := balancedCoordinates_action p b Mt z a
  rw [hfixed Mt (by simpa [Mt] using hM), he, Matrix.transpose_transpose] at h
  exact h.symm

end

end Mumford.PowerTensorCoordinates
