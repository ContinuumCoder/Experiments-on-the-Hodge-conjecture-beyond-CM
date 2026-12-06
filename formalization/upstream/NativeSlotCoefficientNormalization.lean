import MumfordUpstream.NativeSlotCupNormalization
import MumfordUpstream.MixedKunnethCoefficientCup
import Mathlib.LinearAlgebra.Multilinear.Basis

/-! # Ordered Betti products with the coefficients of the marked period -/

namespace Mumford.AbelianProducts

open Module OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.Betti (pullback)
open Mumford.GeometricCorrespondences Mumford.MixedKunnethCoefficientCup
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable (K : Type*) [Field K] [Algebra ℚ K]

private abbrev H1coeff (X : Variety) := K ⊗[ℚ] X.rationalCohomology 1

/-- The ordered actual cup of degree-one Betti classes over the coefficient
field of the marked period. -/
def coefficientOrderedSlotCup (X : Variety) : (n : ℕ) →
    MultilinearMap (by first | exact RingHom.id K | exact K) (fun _ : Fin n => H1coeff K X) (K ⊗[ℚ] X.rationalCohomology n)
  | 0 => MultilinearMap.constOfIsEmpty (by first | exact RingHom.id K | exact K) (fun _ : Fin 0 => H1coeff K X)
      ((1 : K) ⊗ₜ[ℚ] Cycles.Functoriality.UnitCap.cohomologyUnit X)
  | n + 1 => ((coefficientBettiCup K (TopCat.of X.analyticSpace) n 1).compMultilinearMap
      (coefficientOrderedSlotCup X n)).uncurryRight

/-- The coefficient cup specializes to the rational ordered cup on rational
inputs. -/
theorem coefficientOrderedSlotCup_rational (X : Variety) (n : ℕ)
    (v : Fin n → X.rationalCohomology 1) :
    coefficientOrderedSlotCup K X n (fun i => (1 : K) ⊗ₜ[ℚ] v i) =
      (1 : K) ⊗ₜ[ℚ] orderedDegreeOneCup X n v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [coefficientOrderedSlotCup, MultilinearMap.uncurryRight_apply]
    change coefficientBettiCup K (TopCat.of X.analyticSpace) n 1
      (coefficientOrderedSlotCup K X n (fun i => (1 : K) ⊗ₜ[ℚ] Fin.init v i)) ((1 : K) ⊗ₜ[ℚ] v (Fin.last n)) = _
    rw [ih, coefficientBettiCup_tmul, one_mul]
    rfl

private def nativeH1ProductMultilinear : (n : ℕ) → (A : Fin (n + 1) → AbelianVariety) →
    MultilinearMap (by first | exact RingHom.id K | exact K) (fun i => H1coeff K (A i).variety) (K ⊗[ℚ] (finiteProduct n A).variety.rationalCohomology (n + 1))
  | 0, A => by
    refine MultilinearMap.mk' (fun v => v 0) ?_ ?_
    · intro v i x y
      have hi : i = 0 := Fin.eq_zero i
      subst i
      simp
    · intro v i a x
      have hi : i = 0 := Fin.eq_zero i
      subst i
      simp
  | n + 1, A => by
    let X := (A 0).variety
    let Y := (finiteProduct n fun i => A i.succ).variety
    let Z := nativeProduct X Y
    let Q := coefficientNativeExternalCup K X Y 1 (n + 1)
    let t := (degreeCast Z (by omega : 1 + (n + 1) = n + 2)).baseChange K
    let G := nativeH1ProductMultilinear n (fun i => A i.succ)
    let P : H1coeff K X →ₗ[K] MultilinearMap (by first | exact RingHom.id K | exact K) (fun i : Fin (n + 1) => H1coeff K (A i.succ).variety)
        (K ⊗[ℚ] Z.rationalCohomology (n + 2)) :=
      { toFun := fun v => (t.comp (Q v)).compMultilinearMap G
        map_add' := by
          intro v w
          ext g
          simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, map_add, add_apply]
          change t ((Q v) (G g) + (Q w) (G g)) = t ((Q v) (G g)) + t ((Q w) (G g))
          exact map_add t _ _
        map_smul' := by
          intro a v
          ext g
          simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, map_smul, smul_apply]
          change t (a • (Q v) (G g)) = a • t ((Q v) (G g))
          exact map_smul t a _ }
    exact P.uncurryLeft

private theorem nativeH1ProductMultilinear_apply : ∀ (n : ℕ) (A : Fin (n + 1) → AbelianVariety)
    (v : ∀ i, H1coeff K (A i).variety),
    nativeH1ProductMultilinear K n A v = nativeH1ProductClass K n A v
  | 0, _, _ => rfl
  | n + 1, A, v => by
    let X := (A 0).variety
    let Y := (finiteProduct n fun i => A i.succ).variety
    let t := (degreeCast (nativeProduct X Y) (by omega : 1 + (n + 1) = n + 2)).baseChange K
    let Q := coefficientNativeExternalCup K X Y 1 (n + 1) (v 0)
    let G := nativeH1ProductMultilinear K n (fun i => A i.succ)
    change t (Q (G (fun i => v i.succ))) =
      t (Q (nativeH1ProductClass K n (fun i => A i.succ) (fun i => v i.succ)))
    exact congrArg (fun w => t (Q w)) (nativeH1ProductMultilinear_apply n (fun i => A i.succ) (fun i => v i.succ))

/-- After extending coefficients, the actual native exterior word is
the ordered cup of the geometric factor pullbacks. This applies in
particular to the complex marked sixfold and elliptic eigenvectors. -/
theorem nativeH1ProductClass_eq_coefficientOrderedSlotCup (n : ℕ) (A : Fin (n + 1) → AbelianVariety)
    (v : ∀ i, H1coeff K (A i).variety) :
    nativeH1ProductClass K n A v =
      coefficientOrderedSlotCup K (finiteProduct n A).variety (n + 1)
        (fun i => (pullback (factorProjection n A i) 1).baseChange K (v i)) := by
  let P := nativeH1ProductMultilinear K n A
  let Q := (coefficientOrderedSlotCup K (finiteProduct n A).variety (n + 1)).compLinearMap
    (fun i => (pullback (factorProjection n A i) 1).baseChange K)
  have h : P = Q := by
    let b (i : Fin (n + 1)) := Basis.ofVectorSpace ℚ ((A i).variety.rationalCohomology 1)
    apply Basis.ext_multilinear (fun i => (b i).baseChange K)
    intro w
    simp only [P, Q, Basis.baseChange_apply, nativeH1ProductMultilinear_apply, MultilinearMap.compLinearMap_apply,
      LinearMap.baseChange_tmul, nativeH1ProductClass_on_rational, coefficientOrderedSlotCup_rational]
  have hw := DFunLike.congr_fun h v
  simpa only [P, Q, nativeH1ProductMultilinear_apply, MultilinearMap.compLinearMap_apply] using hw

#print axioms nativeH1ProductClass_eq_coefficientOrderedSlotCup

end

end Mumford.AbelianProducts
