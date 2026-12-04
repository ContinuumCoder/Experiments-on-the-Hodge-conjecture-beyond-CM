import MumfordUpstream.CurveProductMiddlePairing
import MumfordUpstream.NativeDegreeFiveProduct

/-! The middle pairing of actual curve products after scalar extension. -/

namespace Mumford.Betti

open CategoryTheory OAI.AlgebraicGeometry OAI.AlgebraicTopology
open Products.CupCohomologyAlgebra
open Mumford.GeometricCorrespondences
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

variable (K : Type*) [Field K] [Algebra ℚ K]

private abbrev H (X : Variety) (n : ℕ) := K ⊗[ℚ] X.rationalCohomology n

private abbrev coefficientPairing (X : Variety) (p : ℕ) (h : p + p = 2 * X.complexDimension) :
    LinearMap.BilinForm K (H K X p) :=
  LinearMap.BilinForm.baseChange K (pairingLinear X p p h)

/-- The same rational normalization works for all scalar-extended
exterior classes in the middle degrees. -/
theorem exists_coefficientNativeProductPairing_factor (X Y : Variety) :
    ∃ κ : ℚ, κ ≠ 0 ∧
      ∀ (p q : ℕ) (hX : p + p = 2 * X.complexDimension)
        (hY : q + q = 2 * Y.complexDimension)
        (a c : H K X p) (b d : H K Y q),
        coefficientPairing K (nativeProduct X Y) (p + q)
          (by rw [nativeProduct_dim]; omega)
          (coefficientNativeExternalCup K X Y p q a b)
          (coefficientNativeExternalCup K X Y p q c d) =
        algebraMap ℚ K ((-1 : ℚ) ^ (q * p) * κ) *
          coefficientPairing K X p hX a c * coefficientPairing K Y q hY b d := by
  let P := nativeProduct X Y
  let : PathConnectedSpace X.analyticSpace := integralProjective_analyticPathConnected X
  let : PathConnectedSpace Y.analyticSpace := integralProjective_analyticPathConnected Y
  let : PathConnectedSpace P.analyticSpace := integralProjective_analyticPathConnected P
  obtain ⟨κ,hκ,h⟩ := exists_product_pairing_factor
    (nativeProductFst X Y) (nativeProductSnd X Y) (nativeProductPointIso X Y).hom
    (nativeProductPointIso_fst X Y) (nativeProductPointIso_snd X Y) (nativeProduct_dim X Y)
  refine ⟨κ,hκ,?_⟩
  intro p q hX hY a c b d
  induction a using TensorProduct.inductionOn with
  | add a a' ha ha' =>
    simp only [map_add, LinearMap.add_apply, add_mul, mul_add, ha, ha']
  | tmul ca a =>
    induction b using TensorProduct.inductionOn with
    | add b b' hb hb' =>
      simp only [map_add, LinearMap.add_apply, mul_add, hb, hb']
    | tmul cb b =>
      induction c using TensorProduct.inductionOn with
      | add c c' hc hc' =>
        simp only [map_add, LinearMap.add_apply, mul_add, add_mul, hc, hc']
      | tmul cc c =>
        induction d using TensorProduct.inductionOn with
        | add d d' hd hd' => simp only [map_add, mul_add, hd, hd']
        | tmul cd d =>
          have hpure :
              pairing (nativeProduct X Y) (p + q) (p + q) (by rw [nativeProduct_dim]; omega)
                (nativeExternalCup X Y p q (a ⊗ₜ[ℚ] b)) (nativeExternalCup X Y p q (c ⊗ₜ[ℚ] d)) =
                (-1 : ℚ) ^ (q * p) * κ * pairing X p p hX a c * pairing Y q q hY b d :=
            h p q p q hX hY a b c d
          simp only [coefficientNativeExternalCup_tmul, coefficientPairing,
            LinearMap.BilinForm.baseChange_tmul, pairingLinear_apply, Algebra.smul_def, hpure]
          simp only [map_mul]
          ring

/-- The right-associated cup of first cohomology classes with extended
coefficients, with the same order as the rational curve product. -/
def coefficientCurveProductMiddleClass : {n : ℕ} → (C : Fin (n + 1) → Variety) →
    ((i : Fin (n + 1)) → H K (C i) 1) → H K (productOfCurves C) (n + 1)
  | 0, _, a => a 0
  | n + 1, C, a =>
    let Y := productOfCurves (n := n) (fun i => C i.succ)
    let P := nativeProduct (C 0) Y
    (cohomologyCast (TopCat.toSSet.obj (TopCat.of P.analyticSpace)) (ModuleCat.of ℚ ℚ)
      (by omega : 1 + (n + 1) = (n + 1) + 1)).baseChange K
      (coefficientNativeExternalCup K (C 0) Y 1 (n + 1) (a 0)
        (coefficientCurveProductMiddleClass (n := n) (fun i => C i.succ) (fun i => a i.succ)))

private theorem coefficientMiddlePairing_cast (X : Variety) {m n : ℕ} (e : m = n)
    (hm : m + m = 2 * X.complexDimension) (hn : n + n = 2 * X.complexDimension)
    (a b : H K X m) :
    let f := (cohomologyCast (TopCat.toSSet.obj (TopCat.of X.analyticSpace))
      (ModuleCat.of ℚ ℚ) e).baseChange K
    coefficientPairing K X n hn (f a) (f b) =
      coefficientPairing K X m hm a b := by
  subst n
  have hf : cohomologyCast (TopCat.toSSet.obj (TopCat.of X.analyticSpace))
      (ModuleCat.of ℚ ℚ) (rfl : m = m) = LinearMap.id := rfl
  simp only [hf, LinearMap.baseChange_id, LinearMap.id_apply]

/-- The five-factor words can be paired in the actual complex Betti
middle pairing by testing their degree-one classes separately. -/
theorem exists_coefficientCurveProductMiddlePairing_factor {n : ℕ}
    (C : Fin (n + 1) → Variety) (hC : ∀ i, (C i).complexDimension = 1) :
    ∃ κ : ℚ, κ ≠ 0 ∧ ∀ (a b : ∀ i, H K (C i) 1),
      coefficientPairing K (productOfCurves C) (n + 1)
        (by rw [productOfCurves_complexDimension C hC]; omega)
        (coefficientCurveProductMiddleClass K C a) (coefficientCurveProductMiddleClass K C b) =
      algebraMap ℚ K κ * ∏ i, coefficientPairing K (C i) 1
        (by simp [hC i]) (a i) (b i) := by
  induction n with
  | zero =>
    refine ⟨1,one_ne_zero,fun a b => ?_⟩
    simp [productOfCurves,coefficientCurveProductMiddleClass]
  | succ n ih =>
    let Y := productOfCurves (fun i => C i.succ)
    let P := nativeProduct (C 0) Y
    have hY : Y.complexDimension = n + 1 :=
      productOfCurves_complexDimension (fun i => C i.succ) (fun i => hC i.succ)
    have hP : P.complexDimension = 1 + (n + 1) := by
      rw [show P.complexDimension = _ from nativeProduct_dim (C 0) Y,hC 0,hY]
    obtain ⟨κ,hκ,h⟩ := exists_coefficientNativeProductPairing_factor K (C 0) Y
    obtain ⟨κ',hκ',h'⟩ := ih (fun i => C i.succ) (fun i => hC i.succ)
    refine ⟨((-1 : ℚ) ^ (n + 1) * κ) * κ',
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hκ) hκ',?_⟩
    intro a b
    let a' := coefficientCurveProductMiddleClass K (n := n) (fun i => C i.succ) (fun i => a i.succ)
    let b' := coefficientCurveProductMiddleClass K (n := n) (fun i => C i.succ) (fun i => b i.succ)
    let e : 1 + (n + 1) = n + 1 + 1 := by omega
    let f := (cohomologyCast (TopCat.toSSet.obj (TopCat.of P.analyticSpace))
      (ModuleCat.of ℚ ℚ) e).baseChange K
    change coefficientPairing K P (n + 1 + 1) (by omega)
      (f (coefficientNativeExternalCup K (C 0) Y 1 (n + 1) (a 0) a'))
      (f (coefficientNativeExternalCup K (C 0) Y 1 (n + 1) (b 0) b')) = _
    rw [coefficientMiddlePairing_cast K P e (by omega) (by omega),
      h 1 (n + 1) (by simp [hC 0]) (by omega),Nat.mul_one]
    have hfb : coefficientPairing K Y (n + 1) (by omega) a' b' =
        algebraMap ℚ K κ' * ∏ i : Fin (n + 1),
          coefficientPairing K (C i.succ) 1 (by simp [hC i.succ])
            (a i.succ) (b i.succ) :=
      h' _ _
    have hFin : (∏ i : Fin (n + 1 + 1),
        coefficientPairing K (C i) 1 (by simp [hC i]) (a i) (b i)) =
      coefficientPairing K (C 0) 1 (by simp [hC 0]) (a 0) (b 0) *
        ∏ i : Fin (n + 1),
          coefficientPairing K (C i.succ) 1 (by simp [hC i.succ]) (a i.succ) (b i.succ) :=
      Fin.prod_univ_succ _
    rw [hFin,hfb]
    simp only [map_mul]
    ring

#print axioms exists_coefficientCurveProductMiddlePairing_factor

end

end Mumford.Betti
