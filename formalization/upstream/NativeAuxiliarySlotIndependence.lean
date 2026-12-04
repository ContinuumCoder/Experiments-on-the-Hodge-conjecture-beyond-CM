import MumfordUpstream.NativeDegreeFiveProduct
import MumfordUpstream.AbelianProducts
import Mathlib.RingTheory.Flat.Domain

/-! # The selected factor words are independent in the actual product Betti group -/

namespace Mumford.AbelianProducts

open OAI.AlgebraicGeometry.ComplexMultiplication.CMAbelianVariety.CM
open Mumford.GeometricCorrespondences
open Mumford.Betti (externalCup_injective_of_pointProduct)
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 4096

variable (K : Type*) [Field K] [Algebra ℚ K]

private abbrev H1 (A : AbelianVariety) := K ⊗[ℚ] A.variety.rationalCohomology 1

private theorem nativeExternalCup_baseChange_injective (X Y : Variety) (p q : ℕ) :
    Function.Injective ((nativeExternalCup X Y p q).baseChange K) := by
  have hinj : Function.Injective (nativeExternalCup X Y p q) := externalCup_injective_of_pointProduct
    (nativeProductFst X Y) (nativeProductSnd X Y) (nativeProductPointIso X Y).hom
    (nativeProductPointIso_fst X Y) (nativeProductPointIso_snd X Y) p q
  obtain ⟨P, hP⟩ := (nativeExternalCup X Y p q).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  have hs : (P.baseChange K).comp ((nativeExternalCup X Y p q).baseChange K) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hP, LinearMap.baseChange_id]
  exact Function.LeftInverse.injective (DFunLike.congr_fun hs)

omit [Algebra ℚ K] in
private theorem independentTensorImages {U V W ι κ : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [Module K U] [Module K V] [Module K W]
    (L : (U ⊗[K] V) →ₗ[K] W) (hL : Function.Injective L) (v : ι → U) (w : κ → V)
    (hv : LinearIndependent K v) (hw : LinearIndependent K w) :
    LinearIndependent K (fun i : ι × κ => L (v i.1 ⊗ₜ[K] w i.2)) := by
  have ht := LinearIndependent.tmul_of_isDomain hv hw
  exact ht.map' L (LinearMap.ker_eq_bot.mpr hL)

private theorem nativeExternalCup_linearIndependent (X Y : Variety) (p q : ℕ) {ι κ : Type*}
    (v : ι → K ⊗[ℚ] X.rationalCohomology p) (w : κ → K ⊗[ℚ] Y.rationalCohomology q)
    (hv : LinearIndependent K v) (hw : LinearIndependent K w) :
    LinearIndependent K (fun i : ι × κ => coefficientNativeExternalCup K X Y p q (v i.1) (w i.2)) := by
  let D := TensorProduct.AlgebraTensorModule.distribBaseChange ℚ K
    (X.rationalCohomology p) (Y.rationalCohomology q)
  let L := (nativeExternalCup X Y p q).baseChange K ∘ₗ D.symm.toLinearMap
  have hinj' := nativeExternalCup_baseChange_injective K X Y p q
  have hL : Function.Injective L := hinj'.comp D.symm.injective
  have h : (fun i : ι × κ => coefficientNativeExternalCup K X Y p q (v i.1) (w i.2)) =
      (fun i : ι × κ => L (v i.1 ⊗ₜ[K] w i.2)) := funext fun _ => rfl
  rw [h]
  exact independentTensorImages K L hL v w hv hw

/-- The genuine Betti cup of one first-cohomology class in each factor of
a finite abelian product, after extension of the coefficient field. -/
def nativeH1ProductClass : (n : ℕ) → (A : Fin (n + 1) → AbelianVariety) →
    (∀ i, H1 K (A i)) → K ⊗[ℚ] (finiteProduct n A).variety.rationalCohomology (n + 1)
  | 0, _, v => v 0
  | n + 1, A, v => by
    let X := (A 0).variety
    let Y := (finiteProduct n fun i => A i.succ).variety
    change K ⊗[ℚ] (nativeProduct X Y).rationalCohomology (n + 2)
    exact ((degreeCast (nativeProduct X Y) (by omega : 1 + (n + 1) = n + 2)).baseChange K)
      (coefficientNativeExternalCup K X Y 1 (n + 1) (v 0) (nativeH1ProductClass n (fun i => A i.succ) (fun i => v i.succ)))

private def headTail {n : ℕ} (I : Fin (n + 1) → Type*) :
    (∀ i, I i) ≃ (I 0 × (∀ i : Fin n, I i.succ)) where
  toFun f := (f 0, fun i => f i.succ)
  invFun f := Fin.cons f.1 f.2
  left_inv f := by funext i; exact Fin.cases rfl (fun _ => rfl) i
  right_inv f := rfl

private theorem degreeCast_injective (X : Variety) {m n : ℕ} (e : m = n) :
    Function.Injective (degreeCast X e) := by
  cases e
  exact fun _ _ h => h

/-- Tensor words formed from linearly independent first-cohomology
classes in each factor stay independent in the actual Betti group. -/
theorem nativeH1ProductClass_linearIndependent : ∀ (n : ℕ) (A : Fin (n + 1) → AbelianVariety)
    (I : Fin (n + 1) → Type*) (v : ∀ i, I i → H1 K (A i)),
    (∀ i, LinearIndependent K (v i)) →
    LinearIndependent K (fun w : ∀ i, I i => nativeH1ProductClass K n A (fun i => v i (w i)))
  | 0, A, I, v, hv => by
    apply (hv 0).comp (fun w : ∀ i, I i => w 0)
    intro f g h
    funext i
    exact Fin.cases h (fun j => j.elim0) i
  | n + 1, A, I, v, hv => by
    let X := (A 0).variety
    let Y := (finiteProduct n fun i => A i.succ).variety
    let f := fun w : (∀ i : Fin (n + 1), I i.succ) =>
      nativeH1ProductClass K n (fun i => A i.succ) (fun i => v i.succ (w i))
    have hTail : LinearIndependent K f :=
      nativeH1ProductClass_linearIndependent n (fun i => A i.succ) (fun i => I i.succ)
        (fun i => v i.succ) (fun i => hv i.succ)
    have h := nativeExternalCup_linearIndependent K X Y 1 (n + 1) (v 0) f (hv 0) hTail
    let t := (degreeCast (nativeProduct X Y) (by omega : 1 + (n + 1) = n + 2)).baseChange K
    have hi : Function.Injective t := Module.Flat.lTensor_preserves_injective_linearMap _
      (degreeCast_injective (nativeProduct X Y) (by omega))
    exact ((h.map' t (LinearMap.ker_eq_bot.mpr hi)).comp (headTail I) (headTail I).injective)

/-- Fixing one eigenline in each of the two elliptic slots leaves the
eight chosen three-label words independent in the actual auxiliary
fifth Betti group. -/
theorem nativeAuxiliaryWord_linearIndependent (B E : AbelianVariety)
    (v : ∀ j : Fin 5, Fin 2 → H1 K (auxiliaryFactor B E j))
    (hv : ∀ j, LinearIndependent K (v j)) (e : Fin 2 → Fin 2) :
    LinearIndependent K (fun w : Fin 3 → Fin 2 =>
      nativeH1ProductClass K 4 (auxiliaryFactor B E) (fun j => v j (Fin.append w e j))) := by
  have h := nativeH1ProductClass_linearIndependent K 4 (auxiliaryFactor B E) (fun _ => Fin 2) v hv
  have hi : Function.Injective (fun w : Fin 3 → Fin 2 => Fin.append w e) := by
    intro u w he
    funext j
    simpa only [Fin.append_left] using congrFun he (Fin.castAdd 2 j)
  exact h.comp _ hi

#print axioms nativeH1ProductClass_linearIndependent
#print axioms nativeAuxiliaryWord_linearIndependent

end

end Mumford.AbelianProducts
