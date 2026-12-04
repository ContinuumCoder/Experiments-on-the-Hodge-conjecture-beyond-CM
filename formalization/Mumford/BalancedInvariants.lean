import Mumford.SlotInvariants
import Mumford.Contractions

/-!
# Balanced `SL₂` invariants in the Mumford tensor model

In positive and negative slots, identify the standard with its dual using
the alternating pairing. Balanced invariant bilinear forms then correspond
to endomorphisms commuting with the independent standard actions. Matrices
with nonzero square determinants are scalar multiples of determinant-one
matrices. Polynomial interpolation along a first-row scaling and then along
`M + t I` extends the commutation relation to all matrices.
-/

namespace Mumford.BalancedInvariants

open Mumford.SlotInvariants
open scoped Polynomial

variable {k L I : Type*} [Field k] [CharZero k] [Fintype L] [Fintype I]
  [DecidableEq L] [DecidableEq I]

abbrev SplitWord (L I : Type*) := Word L I (Fin 2)
abbrev SplitSquare (k L I : Type*) := Matrix (SplitWord L I) (SplitWord L I) k

omit [CharZero k] [DecidableEq L] [DecidableEq I] in
private theorem tensorPower_smul (c : L → k) (M : L → Matrix (Fin 2) (Fin 2) k) :
    tensorPower (I := I) (fun l => c l • M l) =
      (∏ l, c l ^ Fintype.card I) • tensorPower (I := I) M := by
  ext a b
  simp only [tensorPower, Matrix.smul_apply, smul_eq_mul]
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
  simp

omit [CharZero k] in
private theorem eval_charmatrix_neg (M : Matrix (Fin 2) (Fin 2) k) (t : k) :
    (-M).charmatrix.map (Polynomial.evalRingHom t) = M + t • 1 := by
  ext a b
  by_cases h : a = b <;>
    simp [h, Matrix.map_apply, add_comm]

private theorem commute_tensorPower_of_commute_invertible
    (B : SplitSquare k L I)
    (h : ∀ M : L → Matrix (Fin 2) (Fin 2) k, (∀ l, (M l).det ≠ 0) →
      Commute B (tensorPower (I := I) M)) (M : L → Matrix (Fin 2) (Fin 2) k) :
    Commute B (tensorPower (I := I) M) := by
  classical
  let Δ : k[X] := ∏ l, (-(M l)).charpoly
  have hΔ : Δ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => (-(M l)).charpoly_monic.ne_zero
  have hinfinite : Set.Infinite {t | Δ.eval t ≠ 0} := by
    simpa only [Set.compl_ofPred, Polynomial.IsRoot] using
      (Polynomial.finite_setOfPred_isRoot hΔ).infinite_compl
  let H : L → Matrix (Fin 2) (Fin 2) k[X] := fun l => (-(M l)).charmatrix
  let B' := B.map Polynomial.C
  have evalMatrix (t : k) :
      (fun l => (H l).map (Polynomial.evalRingHom t)) = fun l => M l + t • 1 := by
    funext l
    exact eval_charmatrix_neg (M l) t
  have evalB (t : k) : B'.map (Polynomial.evalRingHom t) = B := by
    ext a b
    simp [B', Matrix.map_apply]
  have hpoly : Commute B' (tensorPower (I := I) H) := by
    show B' * tensorPower H = tensorPower H * B'
    apply Matrix.ext
    intro a b
    apply Polynomial.eq_of_infinite_eval_eq
    apply hinfinite.mono
    intro t ht
    have hdet (l : L) : (M l + t • 1 : Matrix (Fin 2) (Fin 2) k).det ≠ 0 := by
      intro hz
      apply ht
      change Polynomial.evalRingHom t (∏ l, (-(M l)).charpoly) = 0
      rw [map_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ l)
      rw [Matrix.charpoly, (Polynomial.evalRingHom t).map_det]
      simpa only [RingHom.mapMatrix_apply, eval_charmatrix_neg] using hz
    change ((B' * tensorPower H).map (Polynomial.evalRingHom t)) a b =
      ((tensorPower H * B').map (Polynomial.evalRingHom t)) a b
    simp only [Matrix.map_mul, evalB, map_tensorPower, evalMatrix]
    exact congrFun₂ (h _ hdet).eq a b
  have hzero := congrArg (fun T : SplitSquare k[X] L I => T.map (Polynomial.evalRingHom 0)) hpoly.eq
  show B * tensorPower M = tensorPower M * B
  simpa only [Matrix.map_mul, evalB, map_tensorPower, evalMatrix, zero_smul, add_zero] using hzero

omit [CharZero k] in
private theorem commute_tensorPower_of_square_det
    (B : SplitSquare k L I)
    (h : ∀ M : L → Matrix (Fin 2) (Fin 2) k, (∀ l, (M l).det = 1) →
      Commute B (tensorPower (I := I) M)) (N : L → Matrix (Fin 2) (Fin 2) k)
    (c : L → k) (hc : ∀ l, c l ≠ 0) (hdet : ∀ l, (N l).det = c l ^ 2) :
    Commute B (tensorPower (I := I) N) := by
  have hs (l : L) : ((c l)⁻¹ • N l).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hdet, inv_mul_cancel₀ (pow_ne_zero _ (hc l))]
  have hsc := (h (fun l => (c l)⁻¹ • N l) hs).eq
  rw [tensorPower_smul, Matrix.mul_smul, Matrix.smul_mul] at hsc
  have hprod : (∏ l, (c l)⁻¹ ^ Fintype.card I) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ => pow_ne_zero _ (inv_ne_zero (hc l))
  show B * tensorPower N = tensorPower N * B
  ext a b
  apply mul_left_cancel₀ hprod
  exact congrFun₂ hsc a b

private def firstRowScale {R : Type*} [Mul R] (r : R) (M : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R := fun i j => if i = 0 then r * M i j else M i j

omit [CharZero k] in
private theorem det_firstRowScale (r : k) (M : Matrix (Fin 2) (Fin 2) k) :
    (firstRowScale r M).det = r * M.det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp [firstRowScale]
  ring

private theorem commute_tensorPower_of_commute_det_one
    (B : SplitSquare k L I)
    (h : ∀ M : L → Matrix (Fin 2) (Fin 2) k, (∀ l, (M l).det = 1) →
      Commute B (tensorPower (I := I) M)) (M : L → Matrix (Fin 2) (Fin 2) k) :
    Commute B (tensorPower (I := I) M) := by
  classical
  apply commute_tensorPower_of_commute_invertible B _ M
  intro N hN
  let sq (n : ℕ) : k := ((n + 1 : ℕ) : k) ^ 2
  have hinj : Function.Injective sq := by
    intro n m hsq
    change (((n + 1 : ℕ) : k) ^ 2) = (((m + 1 : ℕ) : k) ^ 2) at hsq
    have hn : (n + 1) ^ 2 = (m + 1) ^ 2 := by exact_mod_cast hsq
    exact Nat.add_right_cancel (Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0) hn)
  let generic : L → Matrix (Fin 2) (Fin 2) (MvPolynomial L k) :=
    fun l => firstRowScale (MvPolynomial.X l * MvPolynomial.C (N l).det⁻¹)
      ((N l).map MvPolynomial.C)
  have heval (f : L → k) :
      (fun l => (generic l).map (MvPolynomial.eval f)) =
        fun l => firstRowScale (f l * (N l).det⁻¹) (N l) := by
    funext l
    apply Matrix.ext
    intro i j
    change MvPolynomial.eval f (if i = 0 then
      (MvPolynomial.X l * MvPolynomial.C (N l).det⁻¹) * MvPolynomial.C (N l i j)
      else MvPolynomial.C (N l i j)) = _
    by_cases hi : i = 0 <;> simp [firstRowScale, hi]
  have hevalB (f : L → k) : (B.map MvPolynomial.C).map (MvPolynomial.eval f) = B := by
    apply Matrix.ext
    intro i j
    simp [Matrix.map_apply]
  have hpoly : Commute (B.map MvPolynomial.C) (tensorPower (I := I) generic) := by
    show B.map MvPolynomial.C * tensorPower generic = tensorPower generic * B.map MvPolynomial.C
    apply Matrix.ext
    intro a b
    apply MvPolynomial.funext_set (fun _ => Set.range sq) (fun _ => Set.infinite_range_of_injective hinj)
    intro f hf
    choose n hn using fun l => hf l (Set.mem_univ l)
    let N' : L → Matrix (Fin 2) (Fin 2) k := fun l => firstRowScale (f l * (N l).det⁻¹) (N l)
    have hN' (l : L) : (N' l).det = ((n l + 1 : ℕ) : k) ^ 2 := by
      dsimp only [N']
      rw [det_firstRowScale, mul_assoc, inv_mul_cancel₀ (hN l), mul_one]
      exact (hn l).symm
    have hc (l : L) : ((n l + 1 : ℕ) : k) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n l)
    have hresult := (commute_tensorPower_of_square_det B h N' (fun l => ((n l + 1 : ℕ) : k)) hc hN').eq
    change ((B.map MvPolynomial.C * tensorPower generic).map (MvPolynomial.eval f)) a b =
      ((tensorPower generic * B.map MvPolynomial.C).map (MvPolynomial.eval f)) a b
    simp only [Matrix.map_mul, hevalB, map_tensorPower, heval]
    exact congrFun₂ hresult a b
  let dets : L → k := fun l => (N l).det
  have hM : (fun l => (generic l).map (MvPolynomial.eval dets)) = N := by
    rw [heval]
    funext l
    apply Matrix.ext
    intro i j
    by_cases hi : i = 0 <;> simp [dets, firstRowScale, hi, mul_inv_cancel₀ (hN l)]
  have he := congrArg (fun A : SplitSquare (MvPolynomial L k) L I => A.map (MvPolynomial.eval dets)) hpoly.eq
  show B * tensorPower N = tensorPower N * B
  simpa only [Matrix.map_mul, hevalB, map_tensorPower, hM] using he

/-- The centralizer of the independent split `SL₂` actions on the word
basis is contained in the span of independent permutations in the slots. -/
theorem mem_span_permutationMatrix_of_commute_SL2
    (B : SplitSquare k L I)
    (h : ∀ M : L → Matrix (Fin 2) (Fin 2) k, (∀ l, (M l).det = 1) →
      Commute B (tensorPower (I := I) M)) :
    B ∈ Submodule.span k (Set.range (permutationMatrix (R := k) (L := L) (I := I) (D := Fin 2))) :=
  mem_span_permutationMatrix_of_commute_tensorPower B (commute_tensorPower_of_commute_det_one B h)

/-- The matrix of the alternating form in the two-dimensional standard. -/
def omegaMatrix : Matrix (Fin 2) (Fin 2) k := !![0, 1; -1, 0]

omit [CharZero k] in
private theorem omegaMatrix_preservation (M : Matrix (Fin 2) (Fin 2) k) (h : M.det = 1) :
    M.transpose * omegaMatrix * M = omegaMatrix := by
  have hm : M.transpose * omegaMatrix * M = M.det • (omegaMatrix (k := k)) := by
    apply Matrix.ext
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [omegaMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring
  rw [hm, h, one_smul]

omit [CharZero k] in
private theorem omegaMatrix_mul_neg : (omegaMatrix (k := k)) * (-omegaMatrix) = 1 := by
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b <;>
    norm_num [omegaMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- The product of the pairings in all positive and negative slots. -/
def gramMatrix : SplitSquare k L I := tensorPower (fun _ => omegaMatrix)

private def gramInverse : SplitSquare k L I := tensorPower (fun _ => -omegaMatrix)

omit [CharZero k] in
private theorem gramMatrix_mul_inverse :
    (gramMatrix : SplitSquare k L I) * gramInverse = 1 := by
  rw [gramMatrix, gramInverse, ← tensorPower_mul]
  simp only [omegaMatrix_mul_neg, tensorPower_one]

omit [CharZero k] in
/-- The independent determinant-one matrices preserve the product form. -/
theorem gramMatrix_preservation (M : L → Matrix (Fin 2) (Fin 2) k)
    (h : ∀ l, (M l).det = 1) :
    (tensorPower (I := I) M).transpose * gramMatrix * tensorPower (I := I) M = gramMatrix := by
  rw [gramMatrix, ← tensorPower_transpose, ← tensorPower_mul, ← tensorPower_mul]
  simp only [omegaMatrix_preservation _ (h _)]

/-- Matrix of the contractions after permuting the negative slots at each label. -/
def pairingMatrix (σ : SlotPerm L I) : SplitSquare k L I := gramMatrix * permutationMatrix σ⁻¹

/-- The basis vector with `1` in the indicated coordinate. -/
def standardVector (a : Fin 2) : Contractions.Plane k :=
  if a = 0 then (1, 0) else (0, 1)

omit [CharZero k] in
private theorem omegaMatrix_eq (a b : Fin 2) :
    omegaMatrix a b = Contractions.omega (standardVector (k := k) a) (standardVector b) := by
  fin_cases a <;> fin_cases b <;> simp [omegaMatrix, standardVector, Contractions.omega]

omit [CharZero k] in
/-- These matrices have the entries of the original independently chosen
pairings when evaluated on the tensor-product basis. -/
theorem pairingMatrix_eq_labelwisePairing {q : ℕ} (σ : Fin 3 → Equiv.Perm (Fin q))
    (a b : SplitWord (Fin 3) (Fin q)) :
    pairingMatrix σ a b = Contractions.labelwisePairing (R := k) σ
      (fun l i => standardVector (a l i)) (fun l i => standardVector (b l i)) := by
  rw [pairingMatrix, mul_permutationMatrix_apply, inv_inv]
  simp only [gramMatrix, tensorPower, permuteWords_apply, Contractions.labelwisePairing,
    Contractions.permutationPairing, omegaMatrix_eq]

def planeCoordinates (x : Contractions.Plane k) : Fin 2 → k := ![x.1, x.2]

omit [CharZero k] in
private theorem omegaMatrix_apply_coordinates (x y : Contractions.Plane k) :
    dotProduct (planeCoordinates x) (omegaMatrix.mulVec (planeCoordinates y)) =
      Contractions.omega x y := by
  simp [planeCoordinates, omegaMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Contractions.omega]
  ring

omit [CharZero k] in
/-- Evaluating the bilinear matrix on arbitrary decomposable tensors gives
the product of contractions in the manuscript. -/
theorem pairingMatrix_on_pure_tensors {q : ℕ} (σ : SlotPerm (Fin 3) (Fin q))
    (positive negative : Fin 3 → Fin q → Contractions.Plane k) :
    dotProduct (pureCoordinates (fun l i => planeCoordinates (positive l i)))
      ((pairingMatrix σ).mulVec (pureCoordinates (fun l i => planeCoordinates (negative l i)))) =
        Contractions.labelwisePairing σ positive negative := by
  rw [pairingMatrix, ← Matrix.mulVec_mulVec, permutationMatrix_inv_mulVec_pureCoordinates,
    gramMatrix, tensorPower_mulVec_pureCoordinates, dotProduct_pureCoordinates]
  simp only [omegaMatrix_apply_coordinates, Contractions.labelwisePairing,
    Contractions.permutationPairing]

omit [CharZero k] in
private theorem gram_mul_mem_pairing_span (B : SplitSquare k L I)
    (hB : B ∈ Submodule.span k (Set.range (permutationMatrix (R := k)
      (L := L) (I := I) (D := Fin 2)))) :
    (gramMatrix * B) ∈ Submodule.span k (Set.range pairingMatrix) := by
  induction hB using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨σ, rfl⟩ := hX
    exact Submodule.subset_span ⟨σ⁻¹, by simp [pairingMatrix]⟩
  | zero => simp
  | add _ _ _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul c _ _ h => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ c h

omit [CharZero k] in
private theorem pairingMatrix_invariant (σ : SlotPerm L I)
    (M : L → Matrix (Fin 2) (Fin 2) k) (h : ∀ l, (M l).det = 1) :
    (tensorPower (I := I) M).transpose * pairingMatrix σ * tensorPower (I := I) M =
      pairingMatrix σ := by
  let Q := tensorPower (I := I) M
  let J : SplitSquare k L I := gramMatrix
  let P : SplitSquare k L I := permutationMatrix σ⁻¹
  have hpres : Q.transpose * J * Q = J := gramMatrix_preservation M h
  change Q.transpose * (J * P) * Q = J * P
  calc
    _ = Q.transpose * J * (P * Q) := by noncomm_ring
    _ = Q.transpose * J * (Q * P) := by rw [(permutationMatrix_commutes_tensorPower σ⁻¹ M).eq]
    _ = (Q.transpose * J * Q) * P := by noncomm_ring
    _ = J * P := by rw [hpres]

/-- The first fundamental theorem in the balanced split tensor model. For
every number of positive and negative slots, the invariant bilinear forms
are exactly the span of the independent permutation pairings. -/
theorem invariant_form_iff_mem_span_pairings (F : SplitSquare k L I) :
    (∀ M : L → Matrix (Fin 2) (Fin 2) k, (∀ l, (M l).det = 1) →
      (tensorPower (I := I) M).transpose * F * tensorPower (I := I) M = F) ↔
      F ∈ Submodule.span k (Set.range pairingMatrix) := by
  constructor
  · intro hF
    let J : SplitSquare k L I := gramMatrix
    let J' : SplitSquare k L I := gramInverse
    let B := J' * F
    have hJJ' : J * J' = 1 := gramMatrix_mul_inverse
    have hJB : J * B = F := by rw [show B = J' * F by rfl, ← mul_assoc, hJJ', one_mul]
    have hB (M : L → Matrix (Fin 2) (Fin 2) k) (hM : ∀ l, (M l).det = 1) :
        Commute B (tensorPower (I := I) M) := by
      let Q := tensorPower (I := I) M
      have hpres : Q.transpose * J * Q = J := gramMatrix_preservation M hM
      have hright : (Q.transpose * J) * (Q * J') = 1 := by rw [← mul_assoc, hpres, hJJ']
      have hleft := mul_eq_one_comm.mp hright
      have hcomm : (Q.transpose * J) * (B * Q) = (Q.transpose * J) * (Q * B) := by
        calc
          _ = Q.transpose * (J * B) * Q := by noncomm_ring
          _ = F := by rw [hJB]; exact hF M hM
          _ = J * B := hJB.symm
          _ = (Q.transpose * J * Q) * B := by rw [hpres]
          _ = _ := by noncomm_ring
      show B * Q = Q * B
      simpa only [← mul_assoc, hleft, one_mul] using congrArg (fun X => (Q * J') * X) hcomm
    rw [← hJB]
    exact gram_mul_mem_pairing_span B (mem_span_permutationMatrix_of_commute_SL2 B hB)
  · intro hF M hM
    induction hF using Submodule.span_induction with
    | mem X hX => obtain ⟨σ, rfl⟩ := hX; exact pairingMatrix_invariant σ M hM
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [mul_add, add_mul, h₁, h₂]
    | smul c _ _ ih => rw [Matrix.mul_smul, Matrix.smul_mul, ih]

/-- In degree two, the mixed invariant line is generated by the product
polarization. This is the split calculation for the single Poincaré class. -/
theorem one_slot_invariant_iff_scalar_gram (F : SplitSquare k (Fin 3) (Fin 1)) :
    (∀ M : Fin 3 → Matrix (Fin 2) (Fin 2) k, (∀ l, (M l).det = 1) →
      (tensorPower (I := Fin 1) M).transpose * F * tensorPower (I := Fin 1) M = F) ↔
      ∃ c : k, c • gramMatrix = F := by
  rw [invariant_form_iff_mem_span_pairings]
  have identity_pairing : pairingMatrix (1 : SlotPerm (Fin 3) (Fin 1)) =
      (gramMatrix : SplitSquare k (Fin 3) (Fin 1)) := by
    change gramMatrix * (permutationMatrixHom (1⁻¹ : SlotPerm (Fin 3) (Fin 1))) = _
    rw [inv_one, map_one, mul_one]
  have hrange : Set.range pairingMatrix = {gramMatrix (k := k) (L := Fin 3) (I := Fin 1)} := by
    ext B
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨σ, rfl⟩
      rw [Subsingleton.elim σ 1, identity_pairing]
    · rintro rfl
      exact ⟨1, identity_pairing⟩
  rw [hrange, Submodule.mem_span_singleton]

/-- The central `-1` in one standard factor excludes invariant vectors in
odd tensor degree. -/
theorem odd_tensor_fixed_vector_eq_zero {n : ℕ} (hn : Odd n)
    (v : SplitWord (Fin 3) (Fin n) → k)
    (h : ∀ M : Fin 3 → Matrix (Fin 2) (Fin 2) k, (∀ l, (M l).det = 1) →
      (tensorPower (I := Fin n) M).mulVec v = v) : v = 0 := by
  let c : Fin 3 → k := fun l => if l = 0 then -1 else 1
  let M : Fin 3 → Matrix (Fin 2) (Fin 2) k := fun l => c l • 1
  have hM (l : Fin 3) : (M l).det = 1 := by
    change (c l • (1 : Matrix (Fin 2) (Fin 2) k)).det = 1
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    unfold c
    split_ifs <;> norm_num
  have hcenter : tensorPower (I := Fin n) M = -(1 : SplitSquare k (Fin 3) (Fin n)) := by
    change tensorPower (I := Fin n) (fun l => c l • (1 : Matrix (Fin 2) (Fin 2) k)) = _
    rw [tensorPower_smul, tensorPower_one, Fin.prod_univ_three]
    norm_num [c, hn.neg_one_pow]
  have hv := h M hM
  rw [hcenter, Matrix.neg_mulVec, Matrix.one_mulVec] at hv
  funext a
  have ha : -(v a) = v a := congrFun hv a
  change v a = 0
  linear_combination (-(1 / 2) : k) * ha

end Mumford.BalancedInvariants
