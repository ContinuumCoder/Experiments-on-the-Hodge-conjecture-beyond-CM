import MumfordUpstream.FourSlotGeometricEvaluation
import MumfordUpstream.NativeSlotCoefficientNormalization

/-! # Adjoining independent coefficients before the crossed evaluation -/

namespace Mumford.AllPowersPairings

open OAI.AlgebraicGeometry OAI.AlgebraicTopology
open Products.CupCohomology
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open OAI.AlgebraicGeometry.ComplexMultiplication.HomBaseChange.CM
open Mumford.AbelianProducts Mumford.GeometricCorrespondences Mumford.MumfordSquare
open Mumford.MixedKunnethCoefficientCup
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

universe u

variable (K : Type u) [Field K] [Algebra ℚ K]

/-- Package two Betti classes with independently extended coefficients in
the scalar extension of the rational middle tensor. -/
def coefficientPair {X Y : Variety} {p q : ℕ}
    (x : K ⊗[ℚ] X.rationalCohomology p) (y : K ⊗[ℚ] Y.rationalCohomology q) :
    K ⊗[ℚ] (X.rationalCohomology p ⊗[ℚ] Y.rationalCohomology q) :=
  (TensorProduct.AlgebraTensorModule.distribBaseChange ℚ K
    (X.rationalCohomology p) (Y.rationalCohomology q)).symm (x ⊗ₜ[K] y)

theorem coefficientPair_unpack {X Y : Variety} {p q : ℕ}
    (x : K ⊗[ℚ] X.rationalCohomology p) (y : K ⊗[ℚ] Y.rationalCohomology q) :
    TensorProduct.AlgebraTensorModule.distribBaseChange ℚ K
      (X.rationalCohomology p) (Y.rationalCohomology q) (coefficientPair K x y) = x ⊗ₜ[K] y :=
  LinearEquiv.apply_symm_apply _ _

@[simp] theorem coefficientPair_tmul {X Y : Variety} {p q : ℕ} (s t : K)
    (x : X.rationalCohomology p) (y : Y.rationalCohomology q) :
    coefficientPair K (s ⊗ₜ[ℚ] x) (t ⊗ₜ[ℚ] y) = (s * t) ⊗ₜ[ℚ] (x ⊗ₜ[ℚ] y) := by
  simp only [coefficientPair, TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul]

theorem coefficientPair_add_left {X Y : Variety} {p q : ℕ}
    (x x' : K ⊗[ℚ] X.rationalCohomology p) (y : K ⊗[ℚ] Y.rationalCohomology q) :
    coefficientPair K (x + x') y = coefficientPair K x y + coefficientPair K x' y := by
  rw [coefficientPair, TensorProduct.add_tmul, map_add]
  rfl

theorem coefficientPair_add_right {X Y : Variety} {p q : ℕ}
    (x : K ⊗[ℚ] X.rationalCohomology p) (y y' : K ⊗[ℚ] Y.rationalCohomology q) :
    coefficientPair K x (y + y') = coefficientPair K x y + coefficientPair K x y' := by
  rw [coefficientPair, TensorProduct.tmul_add, map_add]
  rfl

theorem coefficientPair_smul_left {X Y : Variety} {p q : ℕ} (s : K)
    (x : K ⊗[ℚ] X.rationalCohomology p) (y : K ⊗[ℚ] Y.rationalCohomology q) :
    coefficientPair K (s • x) y = s • coefficientPair K x y := by
  rw [coefficientPair, ← TensorProduct.smul_tmul', map_smul]
  rfl

theorem coefficientPair_smul_right {X Y : Variety} {p q : ℕ} (s : K)
    (x : K ⊗[ℚ] X.rationalCohomology p) (y : K ⊗[ℚ] Y.rationalCohomology q) :
    coefficientPair K x (s • y) = s • coefficientPair K x y := by
  rw [coefficientPair, TensorProduct.tmul_smul, map_smul]
  rfl

/-- Two rational geometric maps act independently on the extended factors. -/
theorem coefficientPair_map {X X' Y Y' : Variety} {m m' n n' : ℕ}
    (f : X.rationalCohomology m →ₗ[ℚ] X'.rationalCohomology m')
    (g : Y.rationalCohomology n →ₗ[ℚ] Y'.rationalCohomology n')
    (x : K ⊗[ℚ] X.rationalCohomology m) (y : K ⊗[ℚ] Y.rationalCohomology n) :
    ((TensorProduct.map f g).baseChange K) (coefficientPair K x y) =
      coefficientPair K (f.baseChange K x) (g.baseChange K y) := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [coefficientPair_add_left, map_add, hx, hx']
  | tmul s x =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [coefficientPair_add_right, map_add, hy, hy']
    | tmul t y => simp only [coefficientPair_tmul, LinearMap.baseChange_tmul, TensorProduct.map_tmul]

/-- The external cup is compatible with independently extended inputs. -/
theorem nativeExternalCup_coefficientPair (X Y : Variety) (p q : ℕ)
    (x : K ⊗[ℚ] X.rationalCohomology p) (y : K ⊗[ℚ] Y.rationalCohomology q) :
    ((nativeExternalCup X Y p q).baseChange K) (coefficientPair K x y) =
      coefficientNativeExternalCup K X Y p q x y := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [coefficientPair_add_left, map_add, LinearMap.add_apply, hx, hx']
  | tmul s x =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [coefficientPair_add_right, map_add, hy, hy']
    | tmul t y => simp only [coefficientPair_tmul, LinearMap.baseChange_tmul, coefficientNativeExternalCup_tmul]

/-- The sign in the actual middle Künneth cup is the same after extending
each Betti slot independently. -/
theorem coefficientSignedMiddleCup_pair (X Y : Variety) (p q : ℕ)
    (x : K ⊗[ℚ] X.rationalCohomology p) (y : K ⊗[ℚ] Y.rationalCohomology p)
    (z : K ⊗[ℚ] X.rationalCohomology q) (w : K ⊗[ℚ] Y.rationalCohomology q) :
    coefficientSignedMiddleCup K X Y p q (coefficientPair K x y) (coefficientPair K z w) =
      (-1 : ℚ) ^ (p * q) • coefficientPair K
        (coefficientBettiCup K (TopCat.of X.analyticSpace) p q x z)
        (coefficientBettiCup K (TopCat.of Y.analyticSpace) p q y w) := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' =>
    simp only [coefficientPair_add_left, map_add, LinearMap.add_apply, hx, hx']
    rw [coefficientPair_add_left K (X := X) (Y := Y), smul_add]
  | tmul s x =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' =>
      simp only [coefficientPair_add_right, map_add, LinearMap.add_apply, hy, hy']
      rw [coefficientPair_add_right K (X := X) (Y := Y), smul_add]
    | tmul t y =>
      induction z using TensorProduct.inductionOn with
      | add z z' hz hz' =>
        simp only [coefficientPair_add_left, map_add, hz, hz']
        rw [coefficientPair_add_left K (X := X) (Y := Y), smul_add]
      | tmul u z =>
        induction w using TensorProduct.inductionOn with
        | add w w' hw hw' =>
          simp only [coefficientPair_add_right, map_add, hw, hw']
          rw [coefficientPair_add_right K (X := X) (Y := Y), smul_add]
        | tmul v w =>
          have ht : coefficientSignedMiddleCup K X Y p q ((s * t) ⊗ₜ[ℚ] (x ⊗ₜ[ℚ] y))
              ((u * v) ⊗ₜ[ℚ] (z ⊗ₜ[ℚ] w)) =
              (s * t * (u * v)) ⊗ₜ[ℚ] signedMiddleCup X Y p q (x ⊗ₜ[ℚ] y) (z ⊗ₜ[ℚ] w) := by
            simp [coefficientSignedMiddleCup, homBaseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul]
          simp only [coefficientPair_tmul, coefficientBettiCup_tmul]
          rw [ht, signedMiddleCup_tmul, TensorProduct.tmul_smul]
          rw [show s * t * (u * v) = (s * u) * (t * v) by ring]
          rw [coefficientPair_tmul K (X := X) (Y := Y)]

/-- Independent complex or splitting-field labels can be supplied directly
to the genuine ordered cup fold. -/
theorem orderedMixedTensor_coefficientPair (X Y : Variety) (n : ℕ)
    (x : Fin n → K ⊗[ℚ] X.rationalCohomology 1)
    (y : Fin n → K ⊗[ℚ] Y.rationalCohomology 1) :
    orderedMixedTensor K X Y n (fun j => coefficientPair K (x j) (y j)) =
      (-1 : ℚ) ^ (n.choose 2) • coefficientPair K
        (coefficientOrderedSlotCup K X n x) (coefficientOrderedSlotCup K Y n y) := by
  induction n with
  | zero =>
    simp only [Nat.choose_eq_zero_of_lt (by decide : 0 < 2), pow_zero, one_smul,
      coefficientOrderedSlotCup, MultilinearMap.constOfIsEmpty_apply,
      Function.const_apply, coefficientPair_tmul, one_mul, orderedMixedTensor]
  | succ n ih =>
    rw [orderedMixedTensor, show Fin.init (fun j => coefficientPair K (x j) (y j)) =
      (fun j : Fin n => coefficientPair K (Fin.init x j) (Fin.init y j)) from rfl, ih]
    let A := coefficientOrderedSlotCup K X n (Fin.init x)
    let B := coefficientOrderedSlotCup K Y n (Fin.init y)
    let T := coefficientSignedMiddleCup K X Y n 1
    have hsmul : T (((-1 : ℚ) ^ n.choose 2) • coefficientPair K A B) =
        ((-1 : ℚ) ^ n.choose 2) • T (coefficientPair K A B) :=
      (T.restrictScalars ℚ).map_smul _ _
    change T (((-1 : ℚ) ^ n.choose 2) • coefficientPair K A B) _ = _
    have hpair : T (coefficientPair K A B) (coefficientPair K (x (Fin.last n)) (y (Fin.last n))) =
        (-1 : ℚ)^n • coefficientPair K
          (coefficientBettiCup K (TopCat.of X.analyticSpace) n 1 A (x (Fin.last n)))
          (coefficientBettiCup K (TopCat.of Y.analyticSpace) n 1 B (y (Fin.last n))) := by
      simpa only [T, mul_one] using
        coefficientSignedMiddleCup_pair K X Y n 1 A B (x (Fin.last n)) (y (Fin.last n))
    have hExp : n.choose 2 + n = (n+1).choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    rw [hsmul, LinearMap.smul_apply, hpair, smul_smul, ← pow_add, hExp]
    rfl

/-- The degree-ten half correspondence acts on independently extended
degree-five classes by the ordinary cup, including the scheme diagonal. -/
theorem fourSlot_halfAction_is_coefficient_cup (A B E : AbelianVariety)
    (hA : A.variety.complexDimension = 4)
    (F : Correspondence (auxiliaryProduct B E).variety A.variety 3 1)
    (F₂ : Correspondence (halfProduct B E 1).variety (square A) 5 1)
    (hF₂ : FourSlotHalfRealization.{u} A B E hA F F₂)
    (x y : K ⊗[ℚ] (auxiliaryProduct B E).variety.rationalCohomology 5) :
    let S := (auxiliaryProduct B E).variety
    let hY : (square A).complexDimension = 8 := by
      change (nativeProduct A.variety A.variety).complexDimension = 8
      rw [nativeProduct_dim, hA]
    ((evenPullback (repeatedPair A) 1).baseChange K)
      ((F₂.realizedDegreeTen hY).baseChange K
        ((nativeExternalCup S S 5 5).baseChange K (coefficientPair K x y))) =
      coefficientBettiCup K (Betti.Scheme.schemePointSpace A.toOver) 1 1
        ((F.realizedDegreeFive hA).baseChange K x) ((F.realizedDegreeFive hA).baseChange K y) := by
  dsimp only
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' =>
    simp only [coefficientPair_add_left, map_add, LinearMap.add_apply, hx, hx']
  | tmul s x =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [coefficientPair_add_right, map_add, hy, hy']
    | tmul t y =>
      rw [coefficientPair_tmul, fourSlot_halfAction_is_cup A B E hA F F₂ hF₂ K (s * t) x y,
        LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, coefficientBettiCup_tmul]

#print axioms fourSlot_halfAction_is_coefficient_cup
#print axioms coefficientPair_map
#print axioms coefficientSignedMiddleCup_pair
#print axioms orderedMixedTensor_coefficientPair

end

end Mumford.AllPowersPairings
