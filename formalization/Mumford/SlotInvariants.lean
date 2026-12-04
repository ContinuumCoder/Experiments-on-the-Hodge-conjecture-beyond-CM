import Mumford.PermutationCentralizer

/-!
# Independent permutation pairings on the split standard factors

Use the balanced tensor as an endomorphism space via duality. In the basis
of words, simultaneous permutations of the rows and columns are classified
by the number of occurrences of each pair at each label. The entries of the
generic tensor power are the monomials indexed by precisely those counts.
Polynomial evaluation and the finite-group double-centralizer argument then
give the permutation span.
-/

namespace Mumford.SlotInvariants

open Module MvPolynomial

abbrev Word (L I D : Type*) := L → I → D
abbrev SlotPerm (L I : Type*) := L → Equiv.Perm I

section TensorPower

variable {R S L I D : Type*} [CommSemiring R] [CommSemiring S] [Fintype L] [Fintype I]

/-- The independently labelled tensor powers, in the tensor-product basis. -/
def tensorPower (M : L → Matrix D D R) : Matrix (Word L I D) (Word L I D) R :=
  fun a b => ∏ l, ∏ i, M l (a l i) (b l i)

/-- Coordinates of a decomposable tensor in the basis of words. -/
def pureCoordinates (x : L → I → D → R) : Word L I D → R :=
  fun a => ∏ l, ∏ i, x l i (a l i)

theorem tensorPower_mulVec_pureCoordinates [Fintype D] [DecidableEq L] [DecidableEq I]
    (M : L → Matrix D D R) (x : L → I → D → R) :
    (tensorPower M).mulVec (pureCoordinates x) =
      pureCoordinates (fun l i => (M l).mulVec (x l i)) := by
  funext a
  simp only [Matrix.mulVec, dotProduct, tensorPower, pureCoordinates]
  simp_rw [← Finset.prod_mul_distrib]
  simp_rw [Fintype.prod_sum]

theorem dotProduct_pureCoordinates [Fintype D] [DecidableEq L] [DecidableEq I]
    (x y : L → I → D → R) :
    dotProduct (pureCoordinates x) (pureCoordinates y) = ∏ l, ∏ i, dotProduct (x l i) (y l i) := by
  simp only [dotProduct, pureCoordinates]
  simp_rw [← Finset.prod_mul_distrib]
  simp_rw [Fintype.prod_sum]

theorem map_tensorPower (f : R →+* S) (M : L → Matrix D D R) :
    (tensorPower (I := I) M).map f = tensorPower (fun l => (M l).map f) := by
  ext a b
  simp [tensorPower, Matrix.map_apply, map_prod]

theorem tensorPower_mul [Fintype D] [DecidableEq L] [DecidableEq I] (M N : L → Matrix D D R) :
    tensorPower (I := I) (fun l => M l * N l) = tensorPower (I := I) M * tensorPower (I := I) N := by
  apply Matrix.ext
  intro a b
  simp only [tensorPower, Matrix.mul_apply]
  simp_rw [← Finset.prod_mul_distrib]
  simp_rw [Fintype.prod_sum]

theorem tensorPower_transpose (M : L → Matrix D D R) :
    tensorPower (I := I) (fun l => (M l).transpose) = (tensorPower (I := I) M).transpose := by
  rfl

theorem tensorPower_one [DecidableEq D] [DecidableEq (Word L I D)] :
    tensorPower (R := R) (I := I) (fun _ : L => (1 : Matrix D D R)) = 1 := by
  classical
  apply Matrix.ext
  intro a b
  by_cases h : a = b
  · subst b
    simp [tensorPower]
  · have hex : ∃ l i, a l i ≠ b l i := by
      by_contra! hpoint
      exact h (funext fun l => funext (hpoint l))
    obtain ⟨l, i, hi⟩ := hex
    rw [Matrix.one_apply_ne h]
    unfold tensorPower
    exact Finset.prod_eq_zero (Finset.mem_univ l)
      (Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi))

end TensorPower

section Permutations

variable {L I D : Type*}

def permuteWords (σ : SlotPerm L I) : Equiv.Perm (Word L I D) where
  toFun a l i := a l (σ l i)
  invFun a l i := a l ((σ l).symm i)
  left_inv a := by funext l i; simp
  right_inv a := by funext l i; simp

@[simp] theorem permuteWords_apply (σ : SlotPerm L I) (a : Word L I D) (l : L) (i : I) :
    permuteWords σ a l i = a l (σ l i) := rfl

private theorem permuteWords_one :
    (permuteWords (1 : SlotPerm L I) : Equiv.Perm (Word L I D)) = 1 := by
  ext a l i
  rfl

private theorem permuteWords_mul (σ τ : SlotPerm L I) :
    (permuteWords (σ * τ) : Equiv.Perm (Word L I D)) = permuteWords τ * permuteWords σ := by
  ext a l i
  rfl

variable {R : Type*} [CommSemiring R] [DecidableEq (Word L I D)]

/-- The matrix of a permutation pairing, after identifying the balanced
tensor with the endomorphism space by duality. -/
def permutationMatrix (σ : SlotPerm L I) : Matrix (Word L I D) (Word L I D) R :=
  (permuteWords σ).permMatrix R

variable [Fintype (Word L I D)]

def permutationMatrixHom : SlotPerm L I →* Matrix (Word L I D) (Word L I D) R where
  toFun := permutationMatrix
  map_one' := by rw [permutationMatrix, permuteWords_one, Matrix.permMatrix_one]
  map_mul' σ τ := by
    simp only [permutationMatrix, permuteWords_mul, Matrix.permMatrix_mul]

private theorem perm_mul_apply (σ : SlotPerm L I) (T : Matrix (Word L I D) (Word L I D) R)
    (a b : Word L I D) :
    (permutationMatrix σ * T : Matrix (Word L I D) (Word L I D) R) a b = T (permuteWords σ a) b := by
  unfold permutationMatrix
  rw [PEquiv.toMatrix_toPEquiv_mul, Matrix.submatrix_apply, id_eq]

private theorem mul_perm_apply (σ : SlotPerm L I) (T : Matrix (Word L I D) (Word L I D) R)
    (a b : Word L I D) :
    (T * permutationMatrix σ : Matrix (Word L I D) (Word L I D) R) a (permuteWords σ b) = T a b := by
  unfold permutationMatrix
  rw [PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply]

theorem mul_permutationMatrix_apply (σ : SlotPerm L I)
    (T : Matrix (Word L I D) (Word L I D) R) (a b : Word L I D) :
    (T * permutationMatrix σ : Matrix (Word L I D) (Word L I D) R) a b =
      T a (permuteWords σ⁻¹ b) := by
  unfold permutationMatrix
  rw [PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_apply, id_eq]
  rfl

private theorem apply_perm_commuting (σ : SlotPerm L I)
    (T : Matrix (Word L I D) (Word L I D) R) (h : Commute T (permutationMatrix σ))
    (a b : Word L I D) : T a b = T (permuteWords σ a) (permuteWords σ b) := by
  rw [← mul_perm_apply σ T a b, h.eq, perm_mul_apply]

theorem permutationMatrix_commutes_tensorPower [Fintype L] [Fintype I]
    (σ : SlotPerm L I) (M : L → Matrix D D R) :
    Commute (permutationMatrix σ) (tensorPower (I := I) M) := by
  show permutationMatrix σ * tensorPower M = tensorPower M * permutationMatrix σ
  apply Matrix.ext
  intro a b
  obtain ⟨b, rfl⟩ := (permuteWords σ).surjective b
  rw [perm_mul_apply, mul_perm_apply]
  unfold tensorPower
  exact Finset.prod_congr rfl fun l _ => Equiv.prod_comp (σ l) (fun i => M l (a l i) (b l i))

theorem permutationMatrix_inv_mulVec_pureCoordinates {S : Type*} [Fintype L] [Fintype I] [CommRing S]
    (σ : SlotPerm L I) (x : L → I → D → S) :
    (permutationMatrix σ⁻¹).mulVec (pureCoordinates x) =
      pureCoordinates (fun l i => x l (σ l i)) := by
  unfold permutationMatrix
  rw [Matrix.permMatrix_mulVec]
  funext a
  simp only [Function.comp_apply, pureCoordinates, permuteWords_apply]
  apply Finset.prod_congr rfl
  intro l _
  refine (Equiv.prod_comp (σ l) (fun i => x l i (a l ((σ⁻¹) l i)))).symm.trans ?_
  simp only [Pi.inv_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]

end Permutations

section Counts

variable {L I D : Type*} [Fintype L] [Fintype I]

abbrev LabelledPair (L D : Type*) := L × (D × D)

private noncomputable def counts (a b : Word L I D) : LabelledPair L D →₀ ℕ :=
  ∑ l, ∑ i, Finsupp.single (l, a l i, b l i) 1

private theorem counts_apply (a b : Word L I D) (l : L) (z : D × D) :
    counts a b (l, z) = Nat.card {i // (a l i, b l i) = z} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [counts, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single l]
  · simp [Finset.sum_boole]
  · intro l' _ hl'
    simp [hl']
  · simp

private theorem exists_permutation_of_same_counts (a b a' b' : Word L I D)
    (he : counts a b = counts a' b') :
    ∃ σ : SlotPerm L I, permuteWords σ a = a' ∧ permuteWords σ b = b' := by
  classical
  have hfiber (l : L) (z : D × D) :
      Fintype.card {i // (a' l i, b' l i) = z} = Fintype.card {i // (a l i, b l i) = z} := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← counts_apply, ← counts_apply, he]
  let e (l : L) (z : D × D) := Fintype.equivOfCardEq (hfiber l z)
  let σ : SlotPerm L I := fun l => (Equiv.sigmaFiberEquiv fun i => (a' l i, b' l i)).symm.trans
    ((Equiv.sigmaCongrRight (e l)).trans (Equiv.sigmaFiberEquiv fun i => (a l i, b l i)))
  have hpair (l : L) (i : I) : (a l (σ l i), b l (σ l i)) = (a' l i, b' l i) :=
    (e l (a' l i, b' l i) ⟨i, rfl⟩).property
  exact ⟨σ, funext fun l => funext fun i => congrArg Prod.fst (hpair l i),
    funext fun l => funext fun i => congrArg Prod.snd (hpair l i)⟩

end Counts

section Spanning

variable {k L I D : Type*} [Field k] [CharZero k] [Fintype L] [Fintype I] [Fintype D]
  [DecidableEq L] [DecidableEq I] [DecidableEq D]

private theorem commute_perm_commutant_of_tensorPower
    (T : Matrix (Word L I D) (Word L I D) k)
    (hT : ∀ M : L → Matrix D D k, Commute T (tensorPower (I := I) M))
    (S : Matrix (Word L I D) (Word L I D) k)
    (hS : ∀ σ : SlotPerm L I, Commute S (permutationMatrix σ)) : Commute T S := by
  classical
  let generic : L → Matrix D D (MvPolynomial (LabelledPair L D) k) :=
    fun l i j => X (l, i, j)
  have hpoly : Commute (T.map C) (tensorPower (I := I) generic) := by
    show T.map C * tensorPower generic = tensorPower generic * T.map C
    apply Matrix.ext
    intro a b
    apply MvPolynomial.funext
    intro f
    have hgen : (fun l => (generic l).map (eval f)) = fun l i j => f (l, i, j) := by
      funext l i j
      change eval f (X (l, i, j)) = f (l, i, j)
      rw [eval_X]
    have hcoeff : (T.map C).map (eval f) = T := by
      ext i j
      simp [Matrix.map_apply]
    change ((T.map C * tensorPower generic).map (eval f)) a b =
      ((tensorPower generic * T.map C).map (eval f)) a b
    simp only [Matrix.map_mul, hcoeff, map_tensorPower, hgen]
    exact congrFun₂ (hT _).eq a b
  have hsame (a b a' b' : Word L I D) (h : counts a b = counts a' b') : S a b = S a' b' := by
    obtain ⟨σ, h₁, h₂⟩ := exists_permutation_of_same_counts a b a' b' h
    simpa only [h₁, h₂] using apply_perm_commuting σ S (hS σ) a b
  let values (m : LabelledPair L D →₀ ℕ) : k :=
    if h : ∃ p : Word L I D × Word L I D, counts p.1 p.2 = m then S h.choose.1 h.choose.2 else 0
  let scan : MvPolynomial (LabelledPair L D) k →ₗ[k] k :=
    (basisMonomials (LabelledPair L D) k).constr k values
  have hscan (a b : Word L I D) : scan (tensorPower generic a b) = S a b := by
    have hmonomial : tensorPower generic a b = monomial (counts a b) 1 := by
      unfold tensorPower counts
      simp only [generic, X, monomial_sum_one]
    rw [hmonomial]
    change scan (basisMonomials (LabelledPair L D) k (counts a b)) = S a b
    dsimp only [scan]
    rw [Basis.constr_basis]
    unfold values
    have hex : ∃ p : Word L I D × Word L I D, counts p.1 p.2 = counts a b :=
      ⟨(a, b), rfl⟩
    rw [dite_eq_left hex]
    exact hsame _ _ _ _ hex.choose_spec
  have hmul (c : k) (p : MvPolynomial (LabelledPair L D) k) : scan (C c * p) = c * scan p := by
    rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
  have hmul' (c : k) (p : MvPolynomial (LabelledPair L D) k) : scan (p * C c) = scan p * c := by
    rw [mul_comm p, hmul, mul_comm c]
  show T * S = S * T
  ext a b
  have he := congrArg scan (congrFun₂ hpoly.eq a b)
  simpa only [Matrix.mul_apply, Matrix.map_apply, map_sum, hmul, hmul', hscan] using he

/-- In the tensor basis, the simultaneous commutant of the tensor powers is
the linear span of the independent permutations of the slots at each label. -/
theorem mem_span_permutationMatrix_of_commute_tensorPower
    (T : Matrix (Word L I D) (Word L I D) k)
    (hT : ∀ M : L → Matrix D D k, Commute T (tensorPower (I := I) M)) :
    T ∈ Submodule.span k (Set.range (permutationMatrix (R := k) (L := L) (I := I) (D := D))) := by
  let e := Matrix.toLinAlgEquiv' (R := k) (n := Word L I D)
  let ρ : Representation k (SlotPerm L I) (Word L I D → k) :=
    e.toMonoidHom.comp permutationMatrixHom
  have hconj (S : (Word L I D → k) →ₗ[k] Word L I D → k)
      (hS : ∀ σ v, S (ρ σ v) = ρ σ (S v)) (v : Word L I D → k) :
      e T (S v) = S (e T v) := by
    have hm (σ : SlotPerm L I) : Commute (e.symm S) (permutationMatrix σ) := by
      show e.symm S * permutationMatrix σ = permutationMatrix σ * e.symm S
      apply e.injective
      rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
      apply LinearMap.ext
      intro w
      exact hS σ w
    have he := congrArg e (commute_perm_commutant_of_tensorPower T hT (e.symm S) hm).eq
    rw [map_mul, map_mul, AlgEquiv.apply_symm_apply] at he
    exact DFunLike.congr_fun he v
  have hspan := PermutationCentralizer.mem_span_of_commute_commutant ρ (Pi.basisFun k _) (e T) hconj
  have hrange : Set.range ρ = e.toLinearMap '' Set.range permutationMatrix := by
    ext w
    simp only [Set.mem_range, Set.mem_image]
    exact ⟨fun ⟨σ, h⟩ => ⟨permutationMatrix σ, ⟨σ, rfl⟩, h⟩,
      fun ⟨_, ⟨σ, rfl⟩, h⟩ => ⟨σ, h⟩⟩
  rw [hrange, ← Submodule.map_span] at hspan
  obtain ⟨W, hW, hWT⟩ := hspan
  exact e.injective hWT ▸ hW

end Spanning

end Mumford.SlotInvariants
