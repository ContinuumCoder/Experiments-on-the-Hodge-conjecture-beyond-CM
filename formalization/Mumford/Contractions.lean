import Mathlib

/-!
# Four-slot contractions in the Mumford representation

This file checks the coordinate calculations in §4 and Example 4.1 of
*Exceptional Hodge Classes on Mumford Fourfolds*. It works in the split
model with three labeled two-dimensional standard factors.
-/

namespace Mumford.Contractions

abbrev Plane (R : Type*) := R × R

/-- The alternating form in a standard symplectic basis. -/
def omega {R : Type*} [CommRing R] (x y : Plane R) : R :=
  x.1 * y.2 - x.2 * y.1

/-- The two-dimensional identity used in Example 4.1. -/
theorem plucker {R : Type*} [CommRing R] (a b c d : Plane R) :
    omega a b * omega c d = omega a c * omega b d - omega a d * omega b c := by
  unfold omega
  ring

def transformPlane {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (x : Plane R) : Plane R :=
  (M 0 0 * x.1 + M 0 1 * x.2, M 1 0 * x.1 + M 1 1 * x.2)

theorem omega_transform {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (x y : Plane R) :
    omega (transformPlane M x) (transformPlane M y) = M.det * omega x y := by
  rw [Matrix.det_fin_two]
  simp only [omega, transformPlane]
  ring

structure Quartet (R : Type*) where
  a : Plane R
  b : Plane R
  c : Plane R
  d : Plane R

/-- The two bijections from slots \(1,2\) to slots \(3,4\). -/
def crossed {R : Type*} [CommRing R] (choice : Bool) (u : Quartet R) : R :=
  if choice then omega u.a u.d * omega u.b u.c else omega u.a u.c * omega u.b u.d

/-- The third matching, within the two pairs of slots. -/
def within {R : Type*} [CommRing R] (u : Quartet R) : R :=
  omega u.a u.b * omega u.c u.d

theorem within_eq_crossed_sub {R : Type*} [CommRing R] (u : Quartet R) :
    within u = crossed false u - crossed true u := by
  simpa [within, crossed] using plucker u.a u.b u.c u.d

def Quartet.transform {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (u : Quartet R) : Quartet R :=
  ⟨transformPlane M u.a, transformPlane M u.b, transformPlane M u.c, transformPlane M u.d⟩

theorem crossed_invariant {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
    (h : M.det = 1) (choice : Bool) (u : Quartet R) :
    crossed choice (u.transform M) = crossed choice u := by
  cases choice <;> simp [crossed, Quartet.transform, omega_transform, h]

/-- A permutation pairing from positive to negative slots in one standard factor. -/
def permutationPairing {R : Type*} [CommRing R] {q : ℕ} (σ : Equiv.Perm (Fin q))
    (positive negative : Fin q → Plane R) : R :=
  ∏ i, omega (positive i) (negative (σ i))

theorem permutation_pairing_invariant {R : Type*} [CommRing R] {q : ℕ}
    (M : Matrix (Fin 2) (Fin 2) R) (h : M.det = 1) (σ : Equiv.Perm (Fin q))
    (positive negative : Fin q → Plane R) :
    permutationPairing σ (transformPlane M ∘ positive) (transformPlane M ∘ negative) =
      permutationPairing σ positive negative := by
  unfold permutationPairing
  apply Finset.prod_congr rfl
  intro i _
  simp [omega_transform, h]

/-- Each of the three standard factors has its own permutation of the slots. -/
def labelwisePairing {R : Type*} [CommRing R] {q : ℕ}
    (σ : Fin 3 → Equiv.Perm (Fin q)) (positive negative : Fin 3 → Fin q → Plane R) : R :=
  ∏ j, permutationPairing (σ j) (positive j) (negative j)

theorem labelwise_pairing_invariant {R : Type*} [CommRing R] {q : ℕ}
    (M : Fin 3 → Matrix (Fin 2) (Fin 2) R) (h : ∀ j, (M j).det = 1)
    (σ : Fin 3 → Equiv.Perm (Fin q)) (positive negative : Fin 3 → Fin q → Plane R) :
    labelwisePairing σ (fun j => transformPlane (M j) ∘ positive j)
        (fun j => transformPlane (M j) ∘ negative j) = labelwisePairing σ positive negative := by
  unfold labelwisePairing
  exact Finset.prod_congr rfl fun j _ =>
    permutation_pairing_invariant (M j) (h j) (σ j) (positive j) (negative j)

abbrev Profile := Fin 3 → Bool
abbrev ThreeQuartets := Fin 3 → Quartet ℚ

/-- The paper's choice of a matching independently at each standard factor. -/
def independentContraction (choices : Profile) (u : ThreeQuartets) : ℚ :=
  ∏ i, crossed (choices i) (u i)

theorem independent_contraction_invariant (M : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ)
    (h : ∀ i, (M i).det = 1) (choices : Profile) (u : ThreeQuartets) :
    independentContraction choices (fun i => (u i).transform (M i)) =
      independentContraction choices u := by
  unfold independentContraction
  exact Finset.prod_congr rfl fun i _ => crossed_invariant (M i) (h i) (choices i) (u i)

private def quartetTest (choice : Bool) : Quartet ℚ :=
  if choice then ⟨(1, 0), (0, 1), (-1, 0), (0, 1)⟩
  else ⟨(1, 0), (0, 1), (0, 1), (-1, 0)⟩

private theorem crossed_test (p q : Bool) :
    crossed p (quartetTest q) = if p = q then 1 else 0 := by
  cases p <;> cases q <;> norm_num [crossed, quartetTest, omega]

private theorem independent_contraction_test (p q : Profile) :
    independentContraction p (fun i => quartetTest (q i)) = if p = q then 1 else 0 := by
  classical
  by_cases h : p = q
  · subst q
    simp [independentContraction, crossed_test]
  · have hex : ∃ i, p i ≠ q i := by
      by_contra! heq
      exact h (funext heq)
    obtain ⟨i, hi⟩ := hex
    simp only [ite_eq_right h, independentContraction]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [crossed_test, hi]

/-- The eight contractions are already independent on decomposable inputs. -/
theorem independent_contractions_linearly_independent :
    LinearIndependent ℚ independentContraction := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro coefficients h q
  have hq := congrFun h (fun i => quartetTest (q i))
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul, independent_contraction_test, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hq
  exact hq

theorem independent_contractions_finrank :
    Module.finrank ℚ (Submodule.span ℚ (Set.range independentContraction)) = 8 := by
  rw [finrank_span_eq_card independent_contractions_linearly_independent]
  simp [Profile]

/-- Matchings from products of quadratic invariants use one choice at all labels. -/
def sameMatchingContraction (choice : Fin 3) (u : ThreeQuartets) : ℚ :=
  ∏ i, if choice = 0 then crossed false (u i)
    else if choice = 1 then crossed true (u i)
    else within (u i)

theorem same_matching_contractions_finrank_le :
    Module.finrank ℚ (Submodule.span ℚ (Set.range sameMatchingContraction)) ≤ 3 := by
  simpa [Set.finrank] using (finrank_range_le_card (R := ℚ) sameMatchingContraction)

theorem same_matching_cannot_generate_independent_contractions :
    ¬ (Submodule.span ℚ (Set.range independentContraction) ≤
      Submodule.span ℚ (Set.range sameMatchingContraction)) := by
  intro h
  have : FiniteDimensional ℚ (Submodule.span ℚ (Set.range sameMatchingContraction)) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  have bound := (Submodule.finrank_mono h).trans same_matching_contractions_finrank_le
  rw [independent_contractions_finrank] at bound
  omega

section Projectors

open scoped Kronecker

abbrev PairIndex := Bool × Bool
abbrev PairMatrix := Matrix PairIndex PairIndex ℚ
abbrev TripleIndex := (PairIndex × PairIndex) × PairIndex
abbrev TripleMatrix := Matrix TripleIndex TripleIndex ℚ

private def basisVector (index : Bool) : Plane ℚ :=
  if index then (0, 1) else (1, 0)

private def basisQuartet (x y : PairIndex) : Quartet ℚ :=
  ⟨basisVector x.1, basisVector x.2, basisVector y.1, basisVector y.2⟩

private def delta (x y : PairIndex) : ℚ := if x = y then 1 else 0

private def flipMatrix : PairMatrix :=
  fun x y => delta x (y.2, y.1)

/-- Alternating projection for `true`, symmetric projection for `false`. -/
private def factorProjector (alternating : Bool) : PairMatrix :=
  fun x y => (delta x y + (if alternating then -1 else 1) * flipMatrix x y) / 2

/-- The product polarization on a pair of copies of the standard factor. -/
private def factorGram : PairMatrix :=
  fun x y => crossed false (basisQuartet x y)

/-- The contractions of Example 4.1 on a single standard factor. -/
private def factorPairing (alternating : Bool) : PairMatrix :=
  fun x y =>
    let u := basisQuartet x y
    if alternating then within u else crossed false u + crossed true u

private theorem factor_projector_product (s t : Bool) :
    factorProjector s * factorProjector t = if s = t then factorProjector s else 0 := by
  ext x y
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  cases s <;> cases t <;> cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;>
    norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      factorProjector, delta, flipMatrix]

private theorem factor_projector_trace (s : Bool) :
    Matrix.trace (factorProjector s) = if s then 1 else 3 := by
  cases s <;> norm_num [Matrix.trace, Fintype.sum_prod_type, Fintype.sum_bool,
    factorProjector, delta, flipMatrix]

private theorem factor_pairing_eq (s : Bool) :
    factorPairing s = (2 : ℚ) • (factorGram * factorProjector s) := by
  ext x y
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  cases s <;> cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;>
    norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, factorProjector,
      delta, flipMatrix, factorGram, factorPairing, basisQuartet, basisVector, crossed, within, omega]

private theorem factor_gram_sq : factorGram * factorGram = 1 := by
  ext x y
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;>
    norm_num [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      factorGram, basisQuartet, basisVector, crossed, omega, Matrix.one_apply]

private def tensorThree (A B C : PairMatrix) : TripleMatrix :=
  (A ⊗ₖ B) ⊗ₖ C

private theorem tensor_three_apply (A B C : PairMatrix) (x y : TripleIndex) :
    tensorThree A B C x y = A x.1.1 y.1.1 * B x.1.2 y.1.2 * C x.2 y.2 := by
  rfl

private theorem tensor_three_mul (A B C D E F : PairMatrix) :
    tensorThree A B C * tensorThree D E F = tensorThree (A * D) (B * E) (C * F) := by
  simp only [tensorThree, ← Matrix.mul_kronecker_mul]

private theorem tensor_three_trace (A B C : PairMatrix) :
    Matrix.trace (tensorThree A B C) = Matrix.trace A * Matrix.trace B * Matrix.trace C := by
  simp only [tensorThree, Matrix.trace_kronecker]

private theorem tensor_three_one : tensorThree 1 1 1 = 1 := by
  simp only [tensorThree, Matrix.one_kronecker_one]

private def block (s₀ s₁ s₂ : Bool) : TripleMatrix :=
  tensorThree (factorProjector s₀) (factorProjector s₁) (factorProjector s₂)

/-- The trivial summand, alternating at every label. -/
def trivialProjector : TripleMatrix := block true true true

def alternatingPairVector (x : PairIndex) : ℚ :=
  if x.1 = false ∧ x.2 = true then 1 else if x.1 = true ∧ x.2 = false then -1 else 0

/-- The tensor of the alternating vectors in the three standards. -/
def trivialExteriorVector (x : TripleIndex) : ℚ :=
  alternatingPairVector x.1.1 * alternatingPairVector x.1.2 * alternatingPairVector x.2

private theorem alternatingFactor_rankOne (x y : PairIndex) :
    factorProjector true x y = (1 / 2 : ℚ) * alternatingPairVector x * alternatingPairVector y := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [alternatingPairVector, factorProjector, flipMatrix, delta, Matrix.one_apply]

/-- The projector on the trivial line is the rank-one tensor of its
polarization vector with itself, divided by its squared length 8. -/
theorem trivialProjector_rankOne : trivialProjector = (1 / 8 : ℚ) •
    Matrix.vecMulVec trivialExteriorVector trivialExteriorVector := by
  ext x y
  simp only [trivialProjector, block, tensor_three_apply, alternatingFactor_rankOne,
    trivialExteriorVector, Matrix.smul_apply, Matrix.vecMulVec, Matrix.of_apply, smul_eq_mul]
  ring

/-- The summand \(T_i\), alternating at label \(i\) and symmetric at the others. -/
def exceptionalProjector (i : Fin 3) : TripleMatrix :=
  block (i == 0) (i == 1) (i == 2)

private def factorIndex (x : TripleIndex) : Fin 3 → PairIndex :=
  ![x.1.1, x.1.2, x.2]

/-- Reorder the three labels of a matrix index. -/
def relabel (σ : Equiv.Perm (Fin 3)) (x : TripleIndex) : TripleIndex :=
  ((factorIndex x (σ 0), factorIndex x (σ 1)), factorIndex x (σ 2))

private theorem factor_index_relabel (σ : Equiv.Perm (Fin 3)) (x : TripleIndex) (j : Fin 3) :
    factorIndex (relabel σ x) j = factorIndex x (σ j) := by
  fin_cases j <;> rfl

private theorem relabel_inverse (σ : Equiv.Perm (Fin 3)) (x : TripleIndex) :
    relabel σ.symm (relabel σ x) = x := by
  change ((factorIndex (relabel σ x) (σ.symm 0), factorIndex (relabel σ x) (σ.symm 1)),
    factorIndex (relabel σ x) (σ.symm 2)) = x
  simp only [factor_index_relabel, Equiv.apply_symm_apply]
  rfl

private def relabelEquiv (σ : Equiv.Perm (Fin 3)) : TripleIndex ≃ TripleIndex where
  toFun := relabel σ
  invFun := relabel σ.symm
  left_inv := relabel_inverse σ
  right_inv x := by simpa using relabel_inverse σ.symm x

private theorem exceptional_projector_apply (i : Fin 3) (x y : TripleIndex) :
    exceptionalProjector i x y = ∏ j,
      factorProjector (i == j) (factorIndex x j) (factorIndex y j) := by
  rw [Fin.prod_univ_three]
  rfl

theorem exceptional_projector_relabel (σ : Equiv.Perm (Fin 3)) (i : Fin 3)
    (x y : TripleIndex) :
    exceptionalProjector i (relabel σ x) (relabel σ y) = exceptionalProjector (σ i) x y := by
  simp only [exceptional_projector_apply, factor_index_relabel]
  refine Fintype.prod_equiv σ _ _ fun j => ?_
  have hs : (i == j) = (σ i == σ j) := by
    by_cases h : i = j
    · simp [h]
    · simp [h, σ.injective.ne h]
  rw [hs]

/-- The alternating projector on the tensor square of the three-factor standard. -/
def exteriorProjection : TripleMatrix :=
  (1 / 2 : ℚ) • (1 - tensorThree flipMatrix flipMatrix flipMatrix)

theorem exterior_projection_decomposition :
    exteriorProjection = trivialProjector + exceptionalProjector 0 +
      exceptionalProjector 1 + exceptionalProjector 2 := by
  unfold exteriorProjection
  rw [← tensor_three_one]
  ext x y
  simp [trivialProjector, exceptionalProjector, block, tensor_three_apply,
    factorProjector, Matrix.one_apply, delta]
  split_ifs <;> ring

theorem exceptional_projector_trace (i : Fin 3) :
    Matrix.trace (exceptionalProjector i) = 9 := by
  fin_cases i <;> norm_num [exceptionalProjector, block, tensor_three_trace, factor_projector_trace]

theorem exceptional_projectors_multiply (i j : Fin 3) :
    exceptionalProjector i * exceptionalProjector j =
      if i = j then exceptionalProjector i else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [exceptionalProjector, block, tensor_three_mul, factor_projector_product] <;>
    simp [tensorThree]

private theorem trivialProjector_sq : trivialProjector * trivialProjector = trivialProjector := by
  simp [trivialProjector, block, tensor_three_mul, factor_projector_product]

private theorem trivialProjector_mul_exceptional (i : Fin 3) :
    trivialProjector * exceptionalProjector i = 0 := by
  fin_cases i <;>
    simp [trivialProjector, exceptionalProjector, block, tensor_three_mul, factor_projector_product] <;>
    simp [tensorThree]

private theorem exceptional_mul_trivialProjector (i : Fin 3) :
    exceptionalProjector i * trivialProjector = 0 := by
  fin_cases i <;>
    simp [trivialProjector, exceptionalProjector, block, tensor_three_mul, factor_projector_product] <;>
    simp [tensorThree]

/-- The trivial line belongs to the exterior square on both matrix axes. -/
theorem trivialProjector_exterior_supported :
    exteriorProjection * trivialProjector = trivialProjector ∧
      trivialProjector * exteriorProjection = trivialProjector := by
  rw [exterior_projection_decomposition]
  simp only [mul_add, add_mul, trivialProjector_sq, trivialProjector_mul_exceptional,
    exceptional_mul_trivialProjector, add_zero, and_self]

/-- Each of the three exceptional blocks belongs to the exterior square. -/
theorem exceptionalProjector_exterior_supported (i : Fin 3) :
    exteriorProjection * exceptionalProjector i = exceptionalProjector i ∧
      exceptionalProjector i * exteriorProjection = exceptionalProjector i := by
  rw [exterior_projection_decomposition]
  simp only [add_mul, mul_add, trivialProjector_mul_exceptional, exceptional_mul_trivialProjector,
    exceptional_projectors_multiply, zero_add]
  fin_cases i <;> simp

def productGram : TripleMatrix := tensorThree factorGram factorGram factorGram

private theorem product_gram_sq : productGram * productGram = 1 := by
  simp [productGram, tensor_three_mul, factor_gram_sq, tensor_three_one]

def exceptionalPairing (i : Fin 3) : TripleMatrix :=
  tensorThree (factorPairing (i == 0)) (factorPairing (i == 1)) (factorPairing (i == 2))

/-- The bilinear form obtained by independently selecting the two crossed
matchings at each label, in the same coordinates as `exceptionalPairing`. -/
def crossedPairingMatrix (p : Profile) : TripleMatrix :=
  fun x y => independentContraction p (fun j => basisQuartet (factorIndex x j) (factorIndex y j))

/-- The coefficient picked up by the alternating label in the expansion
of the exceptional pairing. -/
def crossedPairingSign (i : Fin 3) (p : Profile) : ℚ := if p i then -1 else 1

private def factorSign (alternating crossedChoice : Bool) : ℚ :=
  if alternating && crossedChoice then -1 else 1

private theorem factorPairing_eq_sum (s : Bool) (x y : PairIndex) :
    factorPairing s x y = ∑ c : Bool, factorSign s c * crossed c (basisQuartet x y) := by
  cases s <;> simp [factorPairing, factorSign, within_eq_crossed_sub, sub_eq_add_neg, add_comm]

private theorem factorSigns_product (i : Fin 3) (p : Profile) :
    (∏ j, factorSign (i == j) (p j)) = crossedPairingSign i p := by
  fin_cases i <;> simp [Fin.prod_univ_three, factorSign, crossedPairingSign]

/-- Plücker's relation at the alternating label and distributivity at all
three labels express each exceptional form as a sum of the eight crossed
pairings available from the geometric construction. -/
theorem exceptional_pairing_expansion (i : Fin 3) :
    exceptionalPairing i = ∑ p : Profile, crossedPairingSign i p • crossedPairingMatrix p := by
  ext x y
  let f (j : Fin 3) (c : Bool) := factorSign (i == j) c *
    crossed c (basisQuartet (factorIndex x j) (factorIndex y j))
  have hf (j : Fin 3) : factorPairing (i == j) (factorIndex x j) (factorIndex y j) =
      ∑ c : Bool, f j c := factorPairing_eq_sum _ _ _
  calc
    exceptionalPairing i x y = ∏ j, factorPairing (i == j) (factorIndex x j) (factorIndex y j) := by
      rw [Fin.prod_univ_three]
      rfl
    _ = ∏ j, ∑ c : Bool, f j c := Finset.prod_congr rfl (by intro j _; exact hf j)
    _ = ∑ p : Profile, ∏ j, f j (p j) := Fintype.prod_sum f
    _ = _ := by
      simp only [f, Finset.prod_mul_distrib, factorSigns_product, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, crossedPairingMatrix, independentContraction]

theorem exceptional_pairing_recovers_projector (i : Fin 3) :
    productGram * exceptionalPairing i = (8 : ℚ) • exceptionalProjector i := by
  have h : exceptionalPairing i = (8 : ℚ) • (productGram * exceptionalProjector i) := by
    unfold exceptionalPairing productGram exceptionalProjector block
    rw [tensor_three_mul]
    ext x y
    simp [factor_pairing_eq, tensor_three_apply]
    ring
  rw [h, Matrix.mul_smul, ← mul_assoc, product_gram_sq, one_mul]

/-- The trace rescaling described in Example 4.1. -/
theorem exceptional_pairing_trace_rescaling (i : Fin 3) :
    (9 / Matrix.trace (productGram * exceptionalPairing i)) •
      (productGram * exceptionalPairing i) = exceptionalProjector i := by
  rw [exceptional_pairing_recovers_projector, Matrix.trace_smul,
    exceptional_projector_trace, smul_smul]
  norm_num

/-- The eight crossed pairings after the polarization identification with
endomorphisms. -/
def crossedEndomorphism (p : Profile) : TripleMatrix := productGram * crossedPairingMatrix p

theorem exceptional_projector_expansion (i : Fin 3) :
    exceptionalProjector i = ∑ p : Profile,
      (crossedPairingSign i p / 8) • crossedEndomorphism p := by
  have h := exceptional_pairing_recovers_projector i
  rw [exceptional_pairing_expansion, Matrix.mul_sum] at h
  simp only [Matrix.mul_smul] at h
  calc
    exceptionalProjector i = (1 / 8 : ℚ) • ((8 : ℚ) • exceptionalProjector i) := by
      norm_num [smul_smul]
    _ = _ := by
      rw [← h, Finset.smul_sum]
      simp [crossedEndomorphism, smul_smul, div_eq_mul_inv, mul_comm]

private def testIndex (j : Fin 3) : TripleIndex :=
  (((false, j == 0), (false, j == 1)), (false, j == 2))

private theorem exceptional_eval (i j : Fin 3) :
    exceptionalProjector i (testIndex j) (testIndex j) = if i = j then 1 / 2 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [exceptionalProjector, block, tensor_three_apply, factorProjector,
      testIndex, flipMatrix, delta]

private theorem trivial_eval (j : Fin 3) :
    trivialProjector (testIndex j) (testIndex j) = 0 := by
  fin_cases j <;>
    norm_num [trivialProjector, block, tensor_three_apply, factorProjector,
      testIndex, flipMatrix, delta]

private theorem exterior_eval (j : Fin 3) :
    exteriorProjection (testIndex j) (testIndex j) = 1 / 2 := by
  fin_cases j <;>
    norm_num [exteriorProjection, tensor_three_apply, Matrix.one_apply,
      testIndex, flipMatrix, delta]

def weightedExceptional (w : Fin 3 → ℚ) : TripleMatrix :=
  w 0 • exceptionalProjector 0 + w 1 • exceptionalProjector 1 + w 2 • exceptionalProjector 2

/-- The three projector coefficients are determined modulo simultaneous translation
when passing to the quotient by the identity and trivial projectors on the exterior square. -/
theorem weighted_exceptional_in_divisor_span_iff (w : Fin 3 → ℚ) :
    (∃ a b : ℚ, weightedExceptional w = a • trivialProjector + b • exteriorProjection) ↔
      w 0 = w 2 ∧ w 1 = w 2 := by
  constructor
  · rintro ⟨a, b, h⟩
    have eval (j : Fin 3) := congrArg (fun M : TripleMatrix => M (testIndex j) (testIndex j)) h
    have h₀ := eval 0
    have h₁ := eval 1
    have h₂ := eval 2
    norm_num [weightedExceptional, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      exceptional_eval, trivial_eval, exterior_eval] at h₀ h₁ h₂
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₀, h₁⟩
    refine ⟨-w 2, w 2, ?_⟩
    rw [exterior_projection_decomposition]
    unfold weightedExceptional
    rw [h₀, h₁]
    ext x y
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

/-- Two independent exceptional directions modulo the two divisor projectors. -/
theorem two_exceptional_directions_independent (a b c d : ℚ)
    (h : a • exceptionalProjector 0 + b • exceptionalProjector 1 =
      c • trivialProjector + d • exteriorProjection) : a = 0 ∧ b = 0 := by
  let w : Fin 3 → ℚ := ![a, b, 0]
  have hw : weightedExceptional w = c • trivialProjector + d • exteriorProjection := by
    simpa [weightedExceptional, w] using h
  simpa [w] using (weighted_exceptional_in_divisor_span_iff w).1 ⟨c, d, hw⟩

section CubicWeights

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The same split matrices with coefficients in a splitting field. -/
def extendCoefficients (A : TripleMatrix) : Matrix TripleIndex TripleIndex K :=
  A.map (algebraMap ℚ K)

/-- The two divisor projectors are independent after any characteristic-zero
change of coefficients. -/
theorem divisor_projectors_relation (a b : K)
    (h : a • extendCoefficients (K := K) trivialProjector +
      b • extendCoefficients (K := K) exteriorProjection = 0) :
    a = 0 ∧ b = 0 := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  let alt : TripleIndex := (((false, true), (false, true)), (false, true))
  have halt : trivialProjector alt alt = 1 / 8 := by
    norm_num [alt, trivialProjector, block, tensor_three_apply, factorProjector, delta, flipMatrix]
  have h₀ := congrArg (fun M : Matrix TripleIndex TripleIndex K => M (testIndex 0) (testIndex 0)) h
  have hb : b = 0 := by
    norm_num [extendCoefficients, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      trivial_eval, exterior_eval] at h₀
    exact h₀
  subst b
  have h₁ := congrArg (fun M : Matrix TripleIndex TripleIndex K => M alt alt) h
  norm_num [extendCoefficients, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, halt] at h₁
  exact ⟨h₁, rfl⟩

/-- Weight the three nontrivial projectors by elements of the splitting field. -/
def splitWeightedExceptional (w : Fin 3 → K) : Matrix TripleIndex TripleIndex K :=
  w 0 • extendCoefficients (exceptionalProjector 0) +
    w 1 • extendCoefficients (exceptionalProjector 1) +
    w 2 • extendCoefficients (exceptionalProjector 2)

private theorem split_weighted_exceptional_apply (w : Fin 3 → K) (x y : TripleIndex) :
    splitWeightedExceptional w x y = ∑ i, w i * algebraMap ℚ K (exceptionalProjector i x y) := by
  rw [Fin.sum_univ_three]
  rfl

/-- The weighted matrix is fixed by a simultaneous action on coefficients and labels
when the coefficients transform by the same permutation as the projectors. -/
theorem split_weighted_exceptional_galois_equivariance (w : Fin 3 → K)
    (g : K ≃ₐ[ℚ] K) (σ : Equiv.Perm (Fin 3)) (h : ∀ i, g (w i) = w (σ i)) (x y : TripleIndex) :
    g (splitWeightedExceptional w (relabel σ x) (relabel σ y)) = splitWeightedExceptional w x y := by
  simp only [split_weighted_exceptional_apply, map_sum, map_mul, AlgEquiv.commutes,
    exceptional_projector_relabel, h]
  exact Fintype.sum_equiv σ _ _ fun _ => rfl

/-- The rational space of vectors fixed by the actions on coefficients and labels. -/
def invariantCoordinates (σ : (K ≃ₐ[ℚ] K) → Equiv.Perm (Fin 3)) :
    Submodule ℚ (TripleIndex → K) where
  carrier := {v | ∀ (g : K ≃ₐ[ℚ] K) (x : TripleIndex), g (v (relabel (σ g) x)) = v x}
  zero_mem' := by simp
  add_mem' := by
    intro v u hv hu g x
    simp only [Pi.add_apply, map_add, hv g x, hu g x]
  smul_mem' := by
    intro q v hv g x
    simp only [Pi.smul_apply, Algebra.smul_def, map_mul, AlgEquiv.commutes, hv g x]

/-- The weighted split matrix restricts to a rational endomorphism of the fixed space. -/
def descendWeightedExceptional (w : Fin 3 → K)
    (σ : (K ≃ₐ[ℚ] K) → Equiv.Perm (Fin 3)) (h : ∀ g i, g (w i) = w (σ g i)) :
    invariantCoordinates σ →ₗ[ℚ] invariantCoordinates σ :=
  ((splitWeightedExceptional w).mulVecLin.restrictScalars ℚ).restrict (by
    intro v hv
    change ∀ (g : K ≃ₐ[ℚ] K) (x : TripleIndex),
      g ((splitWeightedExceptional w).mulVec v (relabel (σ g) x)) =
        (splitWeightedExceptional w).mulVec v x
    intro g x
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
    symm
    refine Fintype.sum_equiv (relabelEquiv (σ g)) _ _ fun y => ?_
    change splitWeightedExceptional w x y * v y =
      g (splitWeightedExceptional w (relabel (σ g) x) (relabel (σ g) y)) *
        g (v (relabel (σ g) y))
    rw [split_weighted_exceptional_galois_equivariance w g (σ g) (h g), hv g y])

/-- The permutation of embeddings induced by postcomposition with a field automorphism. -/
def embeddingPermutation {F : Type*} [Field F] [Algebra ℚ F]
    (e : Fin 3 ≃ (F →ₐ[ℚ] K)) (g : K ≃ₐ[ℚ] K) : Equiv.Perm (Fin 3) where
  toFun i := e.symm (g.toAlgHom.comp (e i))
  invFun i := e.symm (g.symm.toAlgHom.comp (e i))
  left_inv i := by
    apply e.injective
    ext z
    simp
  right_inv i := by
    apply e.injective
    ext z
    simp

private theorem embedding_permutation_apply {F : Type*} [Field F] [Algebra ℚ F]
    (e : Fin 3 ≃ (F →ₐ[ℚ] K)) (g : K ≃ₐ[ℚ] K) (i : Fin 3) (μ : F) :
    g (e i μ) = e (embeddingPermutation e g i) μ := by
  simp [embeddingPermutation]

/-- Enumerate the three embeddings of a cubic field into a common splitting field. -/
noncomputable def cubicEmbeddings {F : Type*} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F]
    (hdeg : Module.finrank ℚ F = 3)
    (hK : ∀ μ : F, ((minpoly ℚ μ).map (algebraMap ℚ K)).Splits) : Fin 3 ≃ (F →ₐ[ℚ] K) :=
  (Fintype.equivFinOfCardEq ((AlgHom.card_of_splits ℚ F K hK).trans hdeg)).symm

/-- The weighted endomorphism of Example 4.1 on the split model's rational fixed space. -/
def cubicWeightEndomorphism {F : Type*} [Field F] [Algebra ℚ F]
    (e : Fin 3 ≃ (F →ₐ[ℚ] K)) (μ : F) :
    invariantCoordinates (embeddingPermutation e) →ₗ[ℚ]
      invariantCoordinates (embeddingPermutation e) :=
  descendWeightedExceptional (fun i => e i μ) (embeddingPermutation e)
    (fun g i => embedding_permutation_apply e g i μ)

private theorem split_weights_eq_of_divisor_span (w : Fin 3 → K) (c d : K)
    (h : splitWeightedExceptional w =
      c • extendCoefficients trivialProjector + d • extendCoefficients exteriorProjection) :
    ∀ i, w i = d := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  intro i
  have hi := congrArg (fun M : Matrix TripleIndex TripleIndex K =>
    M (testIndex i) (testIndex i)) h
  fin_cases i <;>
    apply mul_right_cancel₀ (by norm_num : (1 / 2 : K) ≠ 0) <;>
    simpa [splitWeightedExceptional, extendCoefficients, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, exceptional_eval, trivial_eval, exterior_eval] using hi

omit [Algebra ℚ K] in
private theorem linear_quadratic_weights_independent (x : Fin 3 → K)
    (hx : Function.Injective x) (a b d : K) (h : ∀ i, a * x i + b * x i ^ 2 = d) :
    a = 0 ∧ b = 0 := by
  have hab (j : Fin 3) (hj : j ≠ 0) : a + b * (x 0 + x j) = 0 := by
    have hprod : (x 0 - x j) * (a + b * (x 0 + x j)) = 0 := by
      linear_combination h 0 - h j
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr (fun heq => hj (hx heq).symm))
  have hb : b * (x 1 - x 2) = 0 := by
    linear_combination hab 1 (by decide) - hab 2 (by decide)
  have hbzero : b = 0 := (mul_eq_zero.mp hb).resolve_right
    (sub_ne_zero.mpr (fun heq => (by decide : (1 : Fin 3) ≠ 2) (hx heq)))
  exact ⟨by simpa [hbzero] using hab 1 (by decide), hbzero⟩

/-- For a nonrational element of a cubic field the weights of `μ` and `μ²`
give independent classes modulo the two divisor projectors, as in Example 4.1. -/
theorem cubic_embedding_weights_independent {F : Type*} [Field F] [Algebra ℚ F]
    [FiniteDimensional ℚ F] (hdeg : Module.finrank ℚ F = 3)
    (σ : Fin 3 → F →ₐ[ℚ] K) (hσ : Function.Injective σ) (μ : F)
    (hμ : μ ∉ Set.range (algebraMap ℚ F)) (a b c d : K)
    (h : splitWeightedExceptional (fun i => a * σ i μ + b * σ i (μ ^ 2)) =
      c • extendCoefficients trivialProjector + d • extendCoefficients exteriorProjection) :
    a = 0 ∧ b = 0 := by
  have hp : Nat.Prime (Module.finrank ℚ F) := by rw [hdeg]; decide
  have hgen : IntermediateField.adjoin ℚ {μ} = ⊤ := by
    rcases (IntermediateField.isSimpleOrder_of_finrank_prime ℚ F hp).eq_bot_or_eq_top
      (IntermediateField.adjoin ℚ {μ}) with heq | heq
    · exfalso
      apply hμ
      rw [← IntermediateField.mem_bot, ← heq]
      exact IntermediateField.subset_adjoin ℚ {μ} (Set.mem_singleton μ)
    · exact heq
  have hgen' : Algebra.adjoin ℚ {μ} = ⊤ :=
    Algebra.adjoin_eq_top_of_primitive_element (Algebra.IsAlgebraic.isAlgebraic μ) hgen
  have hinj : Function.Injective (fun i => σ i μ) := by
    intro i j hij
    apply hσ
    apply AlgHom.ext_of_adjoin_eq_top hgen'
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    simpa [hx] using hij
  apply linear_quadratic_weights_independent (fun i => σ i μ) hinj a b d
  simpa only [map_pow] using split_weights_eq_of_divisor_span _ c d h

end CubicWeights

end Projectors

end Mumford.Contractions
