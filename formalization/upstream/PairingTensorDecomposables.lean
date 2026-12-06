import MumfordUpstream.PairingTensorFold
import Mathlib.LinearAlgebra.Multilinear.Curry

/-! # Factoring the actual middle tensor on decomposable label inputs -/

namespace Mumford.GeometricCorrespondences

open OAI.AlgebraicGeometry OAI.AlgebraicTopology
open OAI.AlgebraicGeometry.ComplexMultiplication.HomBaseChange.CM
open Products.CupCohomology
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (K : Type*) [Field K] [Algebra ℚ K]

/-- Ordered multiplication of degree-one classes on the actual variety. -/
def orderedDegreeOneCup (X : Variety) : (n : ℕ) →
    (Fin n → X.rationalCohomology 1) → X.rationalCohomology n
  | 0, _ => Cycles.Functoriality.UnitCap.cohomologyUnit X
  | n + 1, v => singularCohomologyCup (TopCat.of X.analyticSpace) n 1
      (orderedDegreeOneCup X n (Fin.init v)) (v (Fin.last n))

private theorem coefficientSignedMiddleCup_tmul (X Y : Variety) (p q : ℕ)
    (a b : K) (x : MiddleTensor X Y p) (y : MiddleTensor X Y q) :
    coefficientSignedMiddleCup K X Y p q (a ⊗ₜ[ℚ] x) (b ⊗ₜ[ℚ] y) =
      (a * b) ⊗ₜ[ℚ] signedMiddleCup X Y p q x y := by
  simp [coefficientSignedMiddleCup, homBaseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul]

/-- The actual ordered fold on decomposable inputs is the two separate
ordered Betti products. The exponent counts exchanges of two odd factors. -/
theorem orderedMixedTensor_decomposable (X Y : Variety) (n : ℕ)
    (c : Fin n → K) (u : Fin n → X.rationalCohomology 1) (v : Fin n → Y.rationalCohomology 1) :
    orderedMixedTensor K X Y n (fun j => c j ⊗ₜ[ℚ] (u j ⊗ₜ[ℚ] v j)) =
      (∏ j, c j) ⊗ₜ[ℚ] ((-1 : ℚ) ^ (n.choose 2) •
        (orderedDegreeOneCup X n u ⊗ₜ[ℚ] orderedDegreeOneCup Y n v)) := by
  induction n with
  | zero => simp [orderedMixedTensor, orderedDegreeOneCup]
  | succ n ih =>
    rw [orderedMixedTensor, show Fin.init (fun j => c j ⊗ₜ[ℚ] (u j ⊗ₜ[ℚ] v j)) =
      (fun j : Fin n => Fin.init c j ⊗ₜ[ℚ] (Fin.init u j ⊗ₜ[ℚ] Fin.init v j)) from rfl]
    rw [ih, coefficientSignedMiddleCup_tmul, map_smul, LinearMap.smul_apply, signedMiddleCup_tmul,
      smul_smul, ← pow_add, mul_one]
    have hs : (-1 : ℚ) ^ (n.choose 2 + n) = (-1 : ℚ) ^ ((n + 1).choose 2) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [hs]
    rw [Fin.prod_univ_castSucc]
    rfl

/-- The ordered Betti tensor fold as a multilinear map in the input
divisor tensors. -/
def orderedMixedTensorMultilinear (X Y : Variety) : (n : ℕ) →
    MultilinearMap (by first | exact RingHom.id K | exact K) (fun _ : Fin n => K ⊗[ℚ] MiddleTensor X Y 1) (K ⊗[ℚ] MiddleTensor X Y n)
  | 0 => MultilinearMap.constOfIsEmpty (by first | exact RingHom.id K | exact K) (fun _ : Fin 0 => K ⊗[ℚ] MiddleTensor X Y 1)
      (orderedMixedTensor K X Y 0 (fun i => i.elim0))
  | n + 1 => ((coefficientSignedMiddleCup K X Y n 1).compMultilinearMap
      (orderedMixedTensorMultilinear X Y n)).uncurryRight

@[simp] theorem orderedMixedTensorMultilinear_apply (X Y : Variety) (n : ℕ)
    (x : Fin n → K ⊗[ℚ] MiddleTensor X Y 1) :
    orderedMixedTensorMultilinear K X Y n x = orderedMixedTensor K X Y n x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [orderedMixedTensorMultilinear, MultilinearMap.uncurryRight_apply,
      LinearMap.compMultilinearMap_apply, ih, orderedMixedTensor]

/-- An independent finite expansion at each label gives an explicit
expansion of the actual ordered product into the two separate cup folds. -/
theorem orderedMixedTensor_sum_decomposable (X Y : Variety) (n : ℕ)
    {ι : Fin n → Type*} [∀ j, Fintype (ι j)] (c : ∀ j, ι j → K)
    (u : ∀ j, ι j → X.rationalCohomology 1) (v : ∀ j, ι j → Y.rationalCohomology 1) :
    orderedMixedTensor K X Y n (fun j => ∑ a, c j a ⊗ₜ[ℚ] (u j a ⊗ₜ[ℚ] v j a)) =
      ∑ w : (∀ j, ι j), (∏ j, c j (w j)) ⊗ₜ[ℚ] ((-1 : ℚ) ^ (n.choose 2) •
        (orderedDegreeOneCup X n (fun j => u j (w j)) ⊗ₜ[ℚ]
          orderedDegreeOneCup Y n (fun j => v j (w j)))) := by
  have h := (orderedMixedTensorMultilinear K X Y n).map_sum
    (fun j (a : ι j) => c j a ⊗ₜ[ℚ] (u j a ⊗ₜ[ℚ] v j a))
  simpa only [orderedMixedTensorMultilinear_apply, orderedMixedTensor_decomposable] using h

#print axioms orderedMixedTensor_decomposable
#print axioms orderedMixedTensor_sum_decomposable

end

end Mumford.GeometricCorrespondences

namespace Mumford.AllPowersPairings

open CategoryTheory OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.AbelianProducts Mumford.Betti Mumford.GeometricCorrespondences Mumford.SlotInvariants
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (K : Type*) [Field K] [Algebra ℚ K]

/-- The projection from a half product to one label in a given normalized cube. -/
abbrev halfLabelProjection (B E : AbelianVariety) (n : ℕ) (j : Fin 5) (k : Fin (n + 1)) :
    (halfProduct B E n).toOver ⟶ (auxiliaryFactor B E j).toOver :=
  factorProjection n (fun _ => auxiliaryProduct B E) k ≫ factorProjection 4 (auxiliaryFactor B E) j

/-- The expansion of the genuine source pairing tensor records the
negative-slot permutation on the selected label in every summand. -/
theorem actualPairingTensor_sum_decomposable (B E : AbelianVariety) (n : ℕ)
    (σ : SlotPerm (Fin 3) (Fin (n + 1)))
    {ι : Fin 5 → Fin (n + 1) → Type*} [∀ j k, Fintype (ι j k)]
    (c : ∀ j k, ι j k → K)
    (u v : ∀ j k, ι j k → (auxiliaryFactor B E j).variety.rationalCohomology 1) :
    let d := 5 * (n + 1)
    let j (i : Fin d) := (pairingIndices n i).1
    let k (i : Fin d) := (pairingIndices n i).2
    let S := (halfProduct B E n).variety
    actualPairingTensor K B E n σ (fun a b => ∑ e, c a b e ⊗ₜ[ℚ] (u a b e ⊗ₜ[ℚ] v a b e)) =
      ∑ w : (∀ i, ι (j i) (k i)), (∏ i, c (j i) (k i) (w i)) ⊗ₜ[ℚ] ((-1 : ℚ) ^ (d.choose 2) •
        (orderedDegreeOneCup S d (fun i => pullback (halfLabelProjection B E n (j i) (k i)) 1
          (u (j i) (k i) (w i))) ⊗ₜ[ℚ]
          orderedDegreeOneCup S d (fun i => pullback
            (halfLabelProjection B E n (j i) (secondIndex σ (j i) (k i))) 1 (v (j i) (k i) (w i))))) := by
  dsimp only
  rw [actualPairingTensor]
  let d := 5 * (n + 1)
  let j (i : Fin d) := (pairingIndices n i).1
  let k (i : Fin d) := (pairingIndices n i).2
  let S := (halfProduct B E n).variety
  let U (i : Fin d) (w : ι (j i) (k i)) : S.rationalCohomology 1 :=
    pullback (X := S) (halfLabelProjection B E n (j i) (k i)) 1 (u (j i) (k i) w)
  let V (i : Fin d) (w : ι (j i) (k i)) : S.rationalCohomology 1 :=
    pullback (X := S) (halfLabelProjection B E n (j i) (secondIndex σ (j i) (k i))) 1 (v (j i) (k i) w)
  refine Eq.trans ?_ (orderedMixedTensor_sum_decomposable K S S d (fun i => c (j i) (k i)) U V)
  congr 1
  funext l
  change (selectedPairTensorPullback K B E n σ (j l) (k l))
    (∑ e, c (j l) (k l) e ⊗ₜ[ℚ] (u (j l) (k l) e ⊗ₜ[ℚ] v (j l) (k l) e)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro x _
  let f := pullback (X := S) (halfLabelProjection B E n (j l) (k l)) 1
  let g := pullback (X := S) (halfLabelProjection B E n (j l) (secondIndex σ (j l) (k l))) 1
  change ((TensorProduct.map f g).baseChange K)
      (c (j l) (k l) x ⊗ₜ[ℚ] (u (j l) (k l) x ⊗ₜ[ℚ] v (j l) (k l) x)) =
    c (j l) (k l) x ⊗ₜ[ℚ] (f (u (j l) (k l) x) ⊗ₜ[ℚ] g (v (j l) (k l) x))
  rw [LinearMap.baseChange_tmul, TensorProduct.map_tmul]

#print axioms actualPairingTensor_sum_decomposable

end

end Mumford.AllPowersPairings
