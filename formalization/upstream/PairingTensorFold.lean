import MumfordUpstream.PairingMiddleKunneth
import OAI.AlgebraicGeometry.ComplexMultiplication.HomBaseChange
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-! # The exact tensor of the independently matched projective divisors -/

namespace Mumford.GeometricCorrespondences

open CategoryTheory OAI.AlgebraicGeometry OAI.AlgebraicTopology
open OAI.AlgebraicGeometry.ComplexMultiplication.HomBaseChange.CM
open Products.CupCohomology Products.CupCohomologyAlgebra
open Mumford.Betti Mumford.ExternalCupKoszul
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

abbrev MiddleTensor (X Y : Variety) (n : ℕ) := X.rationalCohomology n ⊗[ℚ] Y.rationalCohomology n

private abbrev cup (X : Variety) (p q : ℕ) := singularCohomologyCup (R := ℚ) (TopCat.of X.analyticSpace) p q

/-- The product of middle tensors, with the sign from interchanging the
second and third factors before taking the two actual cups. -/
def signedMiddleCup (X Y : Variety) (p q : ℕ) :
    MiddleTensor X Y p →ₗ[ℚ] MiddleTensor X Y q →ₗ[ℚ] MiddleTensor X Y (p + q) :=
  (-1 : ℚ) ^ (p * q) • TensorProduct.curry
    ((TensorProduct.map (TensorProduct.lift (cup X p q)) (TensorProduct.lift (cup Y p q))).comp
      (TensorProduct.tensorTensorTensorComm ℚ (X.rationalCohomology p) (Y.rationalCohomology p)
        (X.rationalCohomology q) (Y.rationalCohomology q)).toLinearMap)

@[simp] theorem signedMiddleCup_tmul (X Y : Variety) (p q : ℕ)
    (a : X.rationalCohomology p) (b : Y.rationalCohomology p) (c : X.rationalCohomology q) (d : Y.rationalCohomology q) :
    signedMiddleCup X Y p q (a ⊗ₜ[ℚ] b) (c ⊗ₜ[ℚ] d) =
      (-1 : ℚ) ^ (p * q) • (cup X p q a c ⊗ₜ[ℚ] cup Y p q b d) := by
  change (-1 : ℚ) ^ (p * q) •
    (TensorProduct.map (TensorProduct.lift (cup X p q)) (TensorProduct.lift (cup Y p q)))
      ((TensorProduct.tensorTensorTensorComm ℚ (X.rationalCohomology p) (Y.rationalCohomology p)
        (X.rationalCohomology q) (Y.rationalCohomology q)) ((a ⊗ₜ[ℚ] b) ⊗ₜ[ℚ] (c ⊗ₜ[ℚ] d))) = _
  rw [TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul]
  rfl

private theorem evenCup_nativeExternal (X Y : Variety) (p q : ℕ) (a : MiddleTensor X Y p) (b : MiddleTensor X Y q) :
    evenCup (nativeProduct X Y) p q (nativeExternalCup X Y p p a) (nativeExternalCup X Y q q b) =
      nativeExternalCup X Y (p + q) (p + q) (signedMiddleCup X Y p q a b) := by
  induction a using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul a b₁ =>
    induction b using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c d =>
      rw [signedMiddleCup_tmul, map_smul]
      have h := cup_external_mul_external (pointsMap (nativeProductFst X Y))
        (pointsMap (nativeProductSnd X Y)) p p q q a b₁ c d
      have hcast {i j : ℕ} (hij : i = j) (v : (nativeProduct X Y).rationalCohomology i) :
          degreeCast (nativeProduct X Y) hij v =
            cohomologyCast (TopCat.toSSet.obj (TopCat.of (nativeProduct X Y).analyticSpace)) (ModuleCat.of ℚ ℚ) hij v := by
        cases hij
        rfl
      simpa only [evenCup, LinearMap.compr₂_apply, hcast] using! h

variable (K : Type*) [Field K] [Algebra ℚ K]

/-- The signed middle product extended to the common splitting field. -/
def coefficientSignedMiddleCup (X Y : Variety) (p q : ℕ) :
    (K ⊗[ℚ] MiddleTensor X Y p) →ₗ[K] (K ⊗[ℚ] MiddleTensor X Y q) →ₗ[K] K ⊗[ℚ] MiddleTensor X Y (p + q) :=
  (homBaseChange K _ _).comp ((signedMiddleCup X Y p q).baseChange K)

private theorem coefficientCup_nativeExternal (X Y : Variety) (p q : ℕ)
    (a : K ⊗[ℚ] MiddleTensor X Y p) (b : K ⊗[ℚ] MiddleTensor X Y q) :
    coefficientCup K (nativeProduct X Y) p q (((nativeExternalCup X Y p p).baseChange K) a)
      (((nativeExternalCup X Y q q).baseChange K) b) =
      ((nativeExternalCup X Y (p + q) (p + q)).baseChange K) (coefficientSignedMiddleCup K X Y p q a b) := by
  induction a using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul a x =>
    induction b using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul b y =>
      simp [coefficientSignedMiddleCup, coefficientCup_tmul, homBaseChange_tmul,
        TensorProduct.smul_tmul', smul_eq_mul, evenCup_nativeExternal]

private abbrev unit (X : Variety) := Cycles.Functoriality.UnitCap.cohomologyUnit X

/-- The tensor of an ordered mixed-divisor cup before taking the exterior
cup on the product. The multiplication keeps all Koszul signs. -/
def orderedMixedTensor (X Y : Variety) : (n : ℕ) → (Fin n → K ⊗[ℚ] MiddleTensor X Y 1) → K ⊗[ℚ] MiddleTensor X Y n
  | 0, _ => (1 : K) ⊗ₜ[ℚ] (unit X ⊗ₜ[ℚ] unit Y)
  | n + 1, a => coefficientSignedMiddleCup K X Y n 1 (orderedMixedTensor X Y n (Fin.init a)) (a (Fin.last n))

/-- Taking the exterior cup of the specified tensor returns the actual
ordered divisor cup. -/
theorem orderedMixedTensor_exterior (X Y : Variety) (n : ℕ) (a : Fin n → K ⊗[ℚ] MiddleTensor X Y 1) :
    ((nativeExternalCup X Y n n).baseChange K) (orderedMixedTensor K X Y n a) =
      divisorCup K (nativeProduct X Y) n (fun i => ((nativeExternalCup X Y 1 1).baseChange K) (a i)) := by
  induction n with
  | zero =>
    rw [orderedMixedTensor, LinearMap.baseChange_tmul]
    change (1 : K) ⊗ₜ[ℚ] cup (nativeProduct X Y) 0 0
        (pullback (nativeProductFst X Y) 0 (unit X)) (pullback (nativeProductSnd X Y) 0 (unit Y)) =
      (1 : K) ⊗ₜ[ℚ] unit (nativeProduct X Y)
    have hf : pullback (nativeProductFst X Y) 0 (unit X) = unit (nativeProduct X Y) := pullback_cupUnit _
    have hg : pullback (nativeProductSnd X Y) 0 (unit Y) = unit (nativeProduct X Y) := pullback_cupUnit _
    rw [hf, hg]
    exact congrArg (fun z => (1 : K) ⊗ₜ[ℚ] z)
      (cohomologyCup_cupUnit (TopCat.toSSet.obj (TopCat.of (nativeProduct X Y).analyticSpace)) (unit (nativeProduct X Y)))
  | succ n ih =>
    rw [orderedMixedTensor, ← coefficientCup_nativeExternal, ih, divisorCup]
    rfl

end

end Mumford.GeometricCorrespondences

namespace Mumford.AllPowersPairings

open CategoryTheory OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.GeometricCorrespondences Mumford.SlotInvariants
open Mumford.AbelianProducts Mumford.PairingCycleConstruction Mumford.PairingEndomorphismTwists
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (K : Type*) [Field K] [Algebra ℚ K]

/-- The middle tensor of the actual pairing, with one input mixed tensor
for each of the three sixfold and two elliptic labels and for each slot. -/
def actualPairingTensor (B E : AbelianVariety) (n : ℕ) (σ : SlotPerm (Fin 3) (Fin (n + 1)))
    (a : ∀ j : Fin 5, Fin (n + 1) → ScalarH1Pair (K := K) (auxiliaryFactor B E j)) :
    K ⊗[ℚ] MiddleTensor (halfProduct B E n).variety (halfProduct B E n).variety (5 * (n + 1)) :=
  orderedMixedTensor K (halfProduct B E n).variety (halfProduct B E n).variety (5 * (n + 1)) fun i =>
    let (j, k) := pairingIndices n i
    selectedPairTensorPullback K B E n σ j k (a j k)

/-- The actual crossing class is the exterior cup of its explicit middle
tensor, when the divisors have their prescribed mixed Betti classes. -/
theorem actualPairingTensor_exterior (B E : AbelianVariety) (n : ℕ) (σ : SlotPerm (Fin 3) (Fin (n + 1)))
    (a : ∀ j : Fin 5, Fin (n + 1) → ScalarH1Pair (K := K) (auxiliaryFactor B E j))
    (D : ∀ j : Fin 5, Fin (n + 1) → K ⊗[ℚ]
      OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles.RationalDimensionCycle (pairingVariety B E j) 1)
    (hD : ∀ j k, ((pairingVariety B E j).rationalCycleClass 1).baseChange K (D j k) =
      (mixedExternal (auxiliaryFactor B E j) (auxiliaryFactor B E j)).baseChange K (a j k)) :
    ((nativeExternalCup (halfProduct B E n).variety (halfProduct B E n).variety
      (5 * (n + 1)) (5 * (n + 1))).baseChange K) (actualPairingTensor K B E n σ a) = pairingClass K B E n σ D := by
  rw [actualPairingTensor, orderedMixedTensor_exterior, pairingClass]
  congr 1
  funext i
  rcases pairingIndices n i with ⟨j, k⟩
  dsimp only
  rw [hD, selectedPair_pullback_tensor]

#print axioms actualPairingTensor_exterior

end

end Mumford.AllPowersPairings
