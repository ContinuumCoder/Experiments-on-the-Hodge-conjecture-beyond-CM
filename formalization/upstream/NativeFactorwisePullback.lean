import MumfordUpstream.NativeSlotCoefficientNormalization
import MumfordUpstream.CurveTransposeComposition

/-! # Native Künneth words under factorwise algebraic morphisms -/

namespace Mumford.AbelianProducts

open CategoryTheory Module OAI.AlgebraicGeometry
open CategoryTheory.Limits (Fan)
open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.Betti (pullback pullback_comp_eval)
open Mumford.GeometricCorrespondences
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable (K : Type*) [Field K] [Algebra ℚ K]

/-- The ordered product of coefficient Betti classes is natural under an
actual algebraic pullback. -/
theorem coefficientOrderedSlotCup_pullback {X Y : Variety} (f : X.toOver ⟶ Y.toOver) (n : ℕ)
    (v : Fin n → K ⊗[ℚ] Y.rationalCohomology 1) :
    (pullback f n).baseChange K (coefficientOrderedSlotCup K Y n v) =
      coefficientOrderedSlotCup K X n (fun i => (pullback f 1).baseChange K (v i)) := by
  let P := ((pullback f n).baseChange K).compMultilinearMap (coefficientOrderedSlotCup K Y n)
  let Q := (coefficientOrderedSlotCup K X n).compLinearMap (fun _ => (pullback f 1).baseChange K)
  have he : P = Q := by
    let b := Basis.ofVectorSpace ℚ (Y.rationalCohomology 1)
    apply Basis.ext_multilinear (fun _ => b.baseChange K)
    intro w
    simp only [P, Q, LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
      Basis.baseChange_apply, coefficientOrderedSlotCup_rational, LinearMap.baseChange_tmul,
      orderedDegreeOneCup_pullback]
  exact congrArg (fun (U : MultilinearMap K _ _) => U v) he

/-- The morphism of actual finite products induced by given morphisms
in its individual factors. -/
def factorwiseProductMap (n : ℕ) (A B : Fin (n + 1) → AbelianVariety)
    (g : ∀ i, (A i).toOver ⟶ (B i).toOver) :
    (finiteProduct n A).toOver ⟶ (finiteProduct n B).toOver :=
  (finiteProductIsLimit n B).lift (Fan.mk _ fun i => factorProjection n A i ≫ g i)

theorem factorwiseProductMap_proj (n : ℕ) (A B : Fin (n + 1) → AbelianVariety)
    (g : ∀ i, (A i).toOver ⟶ (B i).toOver) (i : Fin (n + 1)) :
    factorwiseProductMap n A B g ≫ factorProjection n B i = factorProjection n A i ≫ g i :=
  (finiteProductIsLimit n B).fac _ (Discrete.mk i)

/-- For the geometric product of the factor morphisms, the actual
pullback applies the individual first-cohomology pullbacks to a native
word and then forms its product. -/
theorem factorwiseProductMap_pullback_word (n : ℕ) (A B : Fin (n + 1) → AbelianVariety)
    (g : ∀ i, (A i).toOver ⟶ (B i).toOver)
    (v : ∀ i, K ⊗[ℚ] (B i).variety.rationalCohomology 1) :
    (pullback (factorwiseProductMap n A B g) (n + 1)).baseChange K
        (nativeH1ProductClass K n B v) =
      nativeH1ProductClass K n A (fun i => (pullback (g i) 1).baseChange K (v i)) := by
  rw [nativeH1ProductClass_eq_coefficientOrderedSlotCup, coefficientOrderedSlotCup_pullback,
    nativeH1ProductClass_eq_coefficientOrderedSlotCup]
  congr 1
  funext i
  have h (x : (B i).variety.rationalCohomology 1) :
      pullback (factorwiseProductMap n A B g) 1 (pullback (factorProjection n B i) 1 x) =
        pullback (factorProjection n A i) 1 (pullback (g i) 1 x) := by
    rw [pullback_comp_eval, factorwiseProductMap_proj, ← pullback_comp_eval]
  have h' : (pullback (factorwiseProductMap n A B g) 1).comp (pullback (factorProjection n B i) 1) =
      (pullback (factorProjection n A i) 1).comp (pullback (g i) 1) := LinearMap.ext h
  have hb := congrArg (LinearMap.baseChange K) h'
  rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at hb
  exact DFunLike.congr_fun hb (v i)

#print axioms factorwiseProductMap_pullback_word

end

end Mumford.AbelianProducts
