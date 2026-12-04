import Mumford.Contractions

/-!
# Label permutations with independent changes of basis

Each of the three blocks uses an antisymmetrizer at its specified label
and symmetrizers at the other two. Independent matrices acting diagonally
on the two slots of each label commute with these blocks.
-/

namespace Mumford.FactorGauge

open Mumford.Contractions
open scoped Kronecker

variable {K : Type*} [Field K] [Algebra ℚ K]

abbrev SplitMatrix := Matrix TripleIndex TripleIndex K
abbrev FactorMatrix (K : Type*) := Matrix Bool Bool K

def pairAt (x : TripleIndex) (j : Fin 3) : PairIndex := ![x.1.1, x.1.2, x.2] j

theorem pairAt_relabel (σ : Equiv.Perm (Fin 3)) (x : TripleIndex) (j : Fin 3) :
    pairAt (relabel σ x) j = pairAt x (σ j) := by
  fin_cases j <;> rfl

def labelPerm (σ : Equiv.Perm (Fin 3)) : Equiv.Perm TripleIndex where
  toFun := relabel σ
  invFun := relabel σ.symm
  left_inv x := by
    change ((pairAt (relabel σ x) (σ.symm 0), pairAt (relabel σ x) (σ.symm 1)),
      pairAt (relabel σ x) (σ.symm 2)) = x
    simp only [pairAt_relabel, Equiv.apply_symm_apply]
    rfl
  right_inv x := by
    change ((pairAt (relabel σ.symm x) (σ 0), pairAt (relabel σ.symm x) (σ 1)),
      pairAt (relabel σ.symm x) (σ 2)) = x
    simp only [pairAt_relabel, Equiv.symm_apply_apply]
    rfl

private def kron3 {R : Type*} [Mul R] (A : Fin 3 → Matrix PairIndex PairIndex R) :
    Matrix TripleIndex TripleIndex R := (A 0 ⊗ₖ A 1) ⊗ₖ A 2

private theorem kron3_apply {R : Type*} [CommMonoid R] (A : Fin 3 → Matrix PairIndex PairIndex R)
    (x y : TripleIndex) : kron3 A x y = ∏ l, A l (pairAt x l) (pairAt y l) := by
  rw [Fin.prod_univ_three]
  rfl

omit [Algebra ℚ K] in
private theorem kron3_mul (A B : Fin 3 → Matrix PairIndex PairIndex K) :
    kron3 A * kron3 B = kron3 (fun l => A l * B l) := by
  simp only [kron3, ← Matrix.mul_kronecker_mul]

omit [Algebra ℚ K] in
private theorem kron3_transpose (A : Fin 3 → Matrix PairIndex PairIndex K) :
    (kron3 A).transpose = kron3 (fun l => (A l).transpose) := rfl

omit [Algebra ℚ K] in
private theorem kron3_smul (c : Fin 3 → K) (A : Fin 3 → Matrix PairIndex PairIndex K) :
    kron3 (fun l => c l • A l) = (∏ l, c l) • kron3 A := by
  ext x y
  simp only [kron3_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

private def pairGauge (A : FactorMatrix K) : Matrix PairIndex PairIndex K := A ⊗ₖ A

/-- The matrix of the two-slot action of arbitrary independent matrices
on the three two-dimensional factors. -/
def gaugeMatrix (M : Fin 3 → FactorMatrix K) : SplitMatrix (K := K) :=
  kron3 (fun l => pairGauge (M l))

omit [Algebra ℚ K] in
theorem gaugeMatrix_apply (M : Fin 3 → FactorMatrix K) (x y : TripleIndex) :
    gaugeMatrix M x y = ∏ l, M l (pairAt x l).1 (pairAt y l).1 * M l (pairAt x l).2 (pairAt y l).2 :=
  kron3_apply _ _ _

omit [Algebra ℚ K] in
theorem gaugeMatrix_transpose (M : Fin 3 → FactorMatrix K) :
    (gaugeMatrix M).transpose = gaugeMatrix (fun l => (M l).transpose) := by
  rw [gaugeMatrix, kron3_transpose]
  rfl

private def pairSwap : Equiv.Perm PairIndex := Equiv.prodComm Bool Bool

omit [Algebra ℚ K] in
private theorem pairGauge_commute_swap (A : FactorMatrix K) :
    Commute (pairGauge A) (pairSwap.permMatrix K) := by
  apply Matrix.ext
  intro x y
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  change ((pairGauge A) * pairSwap.permMatrix K) (a, b) (c, d) =
    (pairSwap.permMatrix K * pairGauge A) (a, b) (c, d)
  rw [PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul]
  change A a d * A b c = A b c * A a d
  exact mul_comm _ _

private def pairProjector (s : Bool) : Matrix PairIndex PairIndex K :=
  (1 / 2 : K) • (1 + (if s then (-1 : K) else 1) • pairSwap.permMatrix K)

omit [Algebra ℚ K] in
private theorem pairProjector_apply (s : Bool) (x y : PairIndex) :
    pairProjector (K := K) s x y =
      ((if x = y then (1 : K) else 0) + (if s then -1 else 1) * (if x = (y.2, y.1) then 1 else 0)) / 2 := by
  have hswap : (pairSwap.permMatrix K) x y = if x = (y.2, y.1) then 1 else 0 := by
    change (if y ∈ (pairSwap.toPEquiv) x then 1 else 0) = _
    have h : y ∈ (pairSwap.toPEquiv) x ↔ x = (y.2, y.1) := by
      change (y ∈ some (pairSwap x)) ↔ _
      rw [Option.mem_def, Option.some.injEq]
      change (x.2, x.1) = y ↔ _
      exact ⟨fun h => congrArg Prod.swap h, fun h => congrArg Prod.swap h⟩
    exact if_congr h rfl rfl
  simp only [pairProjector, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Matrix.one_apply, hswap]
  ring

omit [Algebra ℚ K] in
private theorem pairProjector_commute_pairGauge (s : Bool) (A : FactorMatrix K) :
    Commute (pairProjector s) (pairGauge A) := by
  show pairProjector s * pairGauge A = pairGauge A * pairProjector s
  simp only [pairProjector, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, one_mul, mul_one]
  rw [(pairGauge_commute_swap A).eq]

private theorem extend_exceptional_eq_kron3 (i : Fin 3) :
    (extendCoefficients (K := K) (exceptionalProjector i)) =
      kron3 (fun l => pairProjector (i == l)) := by
  have base : exceptionalProjector i = kron3 (fun l => pairProjector (K := ℚ) (i == l)) := by
    ext x y
    rw [kron3_apply, Fin.prod_univ_three]
    simp only [pairProjector_apply]
    rfl
  have h (s : Bool) (x y : PairIndex) :
      algebraMap ℚ K (pairProjector (K := ℚ) s x y) = pairProjector s x y := by
    have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
    rw [pairProjector_apply, pairProjector_apply]
    split_ifs <;> norm_num
  rw [base]
  ext x y
  change algebraMap ℚ K (kron3 (fun l => pairProjector (K := ℚ) (i == l)) x y) = _
  simp only [kron3_apply, map_prod, h]

/-- The exterior-square block projectors commute with every independent
factor action. The matrices are allowed to be singular. -/
theorem exceptionalProjector_commute_gauge (i : Fin 3) (M : Fin 3 → FactorMatrix K) :
    Commute (extendCoefficients (exceptionalProjector i)) (gaugeMatrix M) := by
  show extendCoefficients (exceptionalProjector i) * gaugeMatrix M =
    gaugeMatrix M * extendCoefficients (exceptionalProjector i)
  rw [extend_exceptional_eq_kron3, gaugeMatrix, kron3_mul, kron3_mul]
  congr 1
  funext l
  exact (pairProjector_commute_pairGauge (i == l) (M l)).eq

def labelMatrix (σ : Equiv.Perm (Fin 3)) : SplitMatrix (K := K) := (labelPerm σ).permMatrix K

theorem labelMatrix_mul_exceptionalProjector (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    labelMatrix σ * extendCoefficients (K := K) (exceptionalProjector i) =
      extendCoefficients (exceptionalProjector (σ i)) * labelMatrix σ := by
  ext x y
  obtain ⟨y, rfl⟩ := (labelPerm σ).surjective y
  rw [labelMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  simp only [Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply]
  change algebraMap ℚ K (exceptionalProjector i (relabel σ x) (relabel σ y)) =
    algebraMap ℚ K (exceptionalProjector (σ i) x y)
  rw [exceptional_projector_relabel]

/-- An arbitrary diagonal change of basis on the three factors followed
by label permutation sends the block at `i` to the block at `σ i`. -/
theorem exceptionalProjector_intertwined_by_gauge_and_labels (σ : Equiv.Perm (Fin 3))
    (M : Fin 3 → FactorMatrix K) (i : Fin 3) :
    (gaugeMatrix M * labelMatrix σ) * extendCoefficients (exceptionalProjector i) =
      extendCoefficients (exceptionalProjector (σ i)) * (gaugeMatrix M * labelMatrix σ) := by
  rw [mul_assoc, labelMatrix_mul_exceptionalProjector, ← mul_assoc,
    ← (exceptionalProjector_commute_gauge (σ i) M).eq, mul_assoc]

private def finTwoBool : Fin 2 ≃ Bool where
  toFun j := j == 1
  invFun b := if b then 1 else 0
  left_inv := by intro j; fin_cases j <;> decide
  right_inv := by intro b; cases b <;> decide

omit [Algebra ℚ K] in
private theorem det_bool (A : FactorMatrix K) :
    A.det = A false false * A true true - A false true * A true false := by
  rw [← Matrix.det_submatrix_equiv_self finTwoBool A, Matrix.det_fin_two]
  rfl

private def planeBasis (b : Bool) : Plane K := if b then (0, 1) else (1, 0)
private def alternatingMatrix : FactorMatrix K := fun x y => omega (planeBasis x) (planeBasis y)

omit [Algebra ℚ K] in
private theorem factor_alternating_congruence (A : FactorMatrix K) :
    A * (alternatingMatrix : FactorMatrix K) * A.transpose = A.det • alternatingMatrix := by
  rw [det_bool]
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, Matrix.smul_apply, alternatingMatrix, planeBasis, omega] <;> ring

private theorem rationalGram_eq_kron3 :
    (extendCoefficients (K := K) productGram) = kron3 (fun _ => pairGauge alternatingMatrix) := by
  have base : productGram = kron3 (fun _ => pairGauge (alternatingMatrix (K := ℚ))) := rfl
  rw [base]
  ext x y
  change algebraMap ℚ K (kron3 (fun _ => pairGauge (alternatingMatrix (K := ℚ))) x y) = _
  simp only [kron3_apply, map_prod]
  apply Finset.prod_congr rfl
  intro l _
  have h (a b : Bool) :
      algebraMap ℚ K (omega (planeBasis (K := ℚ) a) (planeBasis b)) = alternatingMatrix a b := by
    cases a <;> cases b <;> norm_num [alternatingMatrix, planeBasis, omega]
  change algebraMap ℚ K (omega (planeBasis (K := ℚ) (pairAt x l).1) (planeBasis (pairAt y l).1) *
    omega (planeBasis (K := ℚ) (pairAt x l).2) (planeBasis (pairAt y l).2)) = _
  rw [map_mul, h, h]
  rfl

omit [Algebra ℚ K] in
private theorem pairGauge_mul (A B : FactorMatrix K) : pairGauge A * pairGauge B = pairGauge (A * B) :=
  (Matrix.mul_kronecker_mul A B A B).symm

omit [Algebra ℚ K] in
private theorem pairGauge_smul (c : K) (A : FactorMatrix K) : pairGauge (c • A) = (c ^ 2) • pairGauge A := by
  ext x y
  change (c • A) x.1 y.1 * (c • A) x.2 y.2 = _
  simp only [Matrix.smul_apply, smul_eq_mul]
  change (c * A x.1 y.1) * (c * A x.2 y.2) = c ^ 2 * (A x.1 y.1 * A x.2 y.2)
  ring

/-- The multiplier on the first cohomology polarization under the product
action of the three independent factor matrices. -/
def determinantProduct (M : Fin 3 → FactorMatrix K) : K := ∏ l, (M l).det

/-- The product polarization on the tensor square scales by the square
of the product of the three determinants. -/
theorem gaugeMatrix_mul_gram_mul_transpose (M : Fin 3 → FactorMatrix K) :
    gaugeMatrix M * extendCoefficients productGram * (gaugeMatrix M).transpose =
      (determinantProduct M ^ 2) • extendCoefficients productGram := by
  rw [rationalGram_eq_kron3, gaugeMatrix_transpose, gaugeMatrix, gaugeMatrix, kron3_mul, kron3_mul]
  simp only [pairGauge_mul, factor_alternating_congruence, pairGauge_smul, kron3_smul]
  rw [determinantProduct, Finset.prod_pow]

abbrev WeightOneWord := Fin 3 → Bool

def weightOneGauge (M : Fin 3 → FactorMatrix K) : Matrix WeightOneWord WeightOneWord K :=
  fun x y => ∏ l, M l (x l) (y l)

omit [Algebra ℚ K] in
private theorem weightOneGauge_mul (A B : Fin 3 → FactorMatrix K) :
    weightOneGauge A * weightOneGauge B = weightOneGauge (fun l => A l * B l) := by
  ext x y
  simp only [Matrix.mul_apply, weightOneGauge, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun l k => A l (x l) k * B l k (y l))).symm

def weightOneGram : Matrix WeightOneWord WeightOneWord K := weightOneGauge fun _ => alternatingMatrix

omit [Algebra ℚ K] in
theorem weightOneGram_relabel (σ : Equiv.Perm (Fin 3)) (x y : WeightOneWord) :
    (weightOneGram : Matrix WeightOneWord WeightOneWord K) (x ∘ σ) (y ∘ σ) = weightOneGram x y :=
  Equiv.prod_comp σ (fun l => alternatingMatrix (x l) (y l))

theorem weightOneGram_eq_rational_map (x y : WeightOneWord) :
    weightOneGram x y = algebraMap ℚ K ((weightOneGram (K := ℚ)) x y) := by
  change (∏ l : Fin 3, alternatingMatrix (x l) (y l)) =
    algebraMap ℚ K (∏ l : Fin 3, (alternatingMatrix (K := ℚ)) (x l) (y l))
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro l _
  cases h₁ : x l <;> cases h₂ : y l <;> norm_num [alternatingMatrix, planeBasis, omega]

omit [Algebra ℚ K] in
theorem weightOneGauge_mul_gram_mul_transpose (M : Fin 3 → FactorMatrix K) :
    weightOneGauge M * weightOneGram * (weightOneGauge M).transpose =
      determinantProduct M • weightOneGram := by
  change weightOneGauge M * weightOneGauge (fun _ => alternatingMatrix) *
      weightOneGauge (fun l => (M l).transpose) = determinantProduct M • weightOneGram
  rw [weightOneGauge_mul, weightOneGauge_mul]
  ext x y
  simp only [weightOneGauge, factor_alternating_congruence, Matrix.smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, determinantProduct, weightOneGram]

omit [Algebra ℚ K] in
/-- The equality of the two scaled weight-one polarization matrices is
equivalent to the equality of their scalar multipliers. -/
theorem scaled_weightOneGauge_preserves_gram_iff (M : Fin 3 → FactorMatrix K) (a b : K) :
    a • (weightOneGauge M * weightOneGram * (weightOneGauge M).transpose) = b • weightOneGram ↔
      a * determinantProduct M = b := by
  rw [weightOneGauge_mul_gram_mul_transpose, smul_smul]
  constructor
  · intro h
    have hentry : (weightOneGram : Matrix WeightOneWord WeightOneWord K) (fun _ => false) (fun _ => true) = 1 := by
      simp [weightOneGram, weightOneGauge, alternatingMatrix, planeBasis, omega]
    have hc := congrArg (fun A : Matrix WeightOneWord WeightOneWord K => A (fun _ => false) (fun _ => true)) h
    simpa only [Matrix.smul_apply, smul_eq_mul, hentry, mul_one] using hc
  · intro h
    rw [h]

omit [Algebra ℚ K] in
/-- A product action preserves the weight-one polarization matrix
exactly when its three determinant characters multiply to one. -/
theorem weightOneGauge_preserves_gram_iff (M : Fin 3 → FactorMatrix K) :
    weightOneGauge M * weightOneGram * (weightOneGauge M).transpose = weightOneGram ↔
      determinantProduct M = 1 := by
  simpa only [one_smul, one_mul] using scaled_weightOneGauge_preserves_gram_iff M 1 1

/-- Lowering the projector by the product polarization gives a tensor
whose gauge multiplier is the square of the weight-one multiplier. -/
theorem gaugeMatrix_mul_polarizedProjector_mul_transpose (M : Fin 3 → FactorMatrix K) (i : Fin 3) :
    gaugeMatrix M * (extendCoefficients productGram * extendCoefficients (exceptionalProjector i)) *
        (gaugeMatrix M).transpose =
      (determinantProduct M ^ 2) • (extendCoefficients productGram * extendCoefficients (exceptionalProjector i)) := by
  have h := (exceptionalProjector_commute_gauge i (fun l => (M l).transpose)).eq
  rw [← gaugeMatrix_transpose] at h
  rw [mul_assoc, mul_assoc, h, ← mul_assoc (extendCoefficients productGram), ← mul_assoc, ← mul_assoc,
    gaugeMatrix_mul_gram_mul_transpose, Matrix.smul_mul]

/-- When the change of weight-one polarization coordinates sends `a` to
`b`, its square gives the corresponding normalization on the projector. -/
theorem polarizedProjector_gauge_normalization (M : Fin 3 → FactorMatrix K) (i : Fin 3)
    (a b : K) (h : a * determinantProduct M = b) :
    (a ^ 2) • (gaugeMatrix M * (extendCoefficients productGram *
      extendCoefficients (exceptionalProjector i)) * (gaugeMatrix M).transpose) =
      (b ^ 2) • (extendCoefficients productGram * extendCoefficients (exceptionalProjector i)) := by
  rw [gaugeMatrix_mul_polarizedProjector_mul_transpose, smul_smul, ← mul_pow, h]

end Mumford.FactorGauge
