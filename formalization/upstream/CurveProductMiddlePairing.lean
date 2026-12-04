import MumfordUpstream.CurveProductPrimitive
import MumfordUpstream.ProjectiveAnalyticConnected

/-! # The actual cup pairing of the middle degree-one Künneth component -/

namespace Mumford.Betti

open CategoryTheory OAI.AlgebraicGeometry OAI.AlgebraicTopology
open Products.CupCohomologyAlgebra
open Mumford.GeometricCorrespondences Mumford.ExternalCupKoszul
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem productOfCurves_complexDimension {n : ℕ} (C : Fin (n + 1) → Variety)
    (hC : ∀ i, (C i).complexDimension = 1) :
    (productOfCurves C).complexDimension = n + 1 := by
  induction n with
  | zero => exact hC 0
  | succ n ih =>
    change (nativeProduct (C 0) (productOfCurves (fun i => C i.succ))).complexDimension = _
    rw [nativeProduct_dim,hC 0,ih _ (fun i => hC i.succ)]
    omega

private abbrev degreeTransport (X : Variety) {m n : ℕ} (h : m = n) :=
  cohomologyCast (TopCat.toSSet.obj (TopCat.of X.analyticSpace)) (ModuleCat.of ℚ ℚ) h

private theorem middlePairing_transport (X : Variety) {m n : ℕ} (e : m = n)
    (hm : m + m = 2 * X.complexDimension) (hn : n + n = 2 * X.complexDimension)
    (a b : X.rationalCohomology m) :
    pairing X n n hn (degreeTransport X e a) (degreeTransport X e b) =
      pairing X m m hm a b := by
  subst n
  rfl

/-- On the multidegree-one part the actual middle cup pairing is the
product of the pairings on the factors, up to one nonzero rational
normalization depending only on the selected projective products. -/
theorem exists_curveProductMiddlePairing_factor {n : ℕ} (C : Fin (n + 1) → Variety)
    (hC : ∀ i, (C i).complexDimension = 1) :
    ∃ κ : ℚ, κ ≠ 0 ∧ ∀ (a b : ∀ i, (C i).rationalCohomology 1),
      pairing (productOfCurves C) (n + 1) (n + 1)
        (by rw [productOfCurves_complexDimension C hC]; omega)
        (curveProductMiddleClass C a) (curveProductMiddleClass C b) =
          κ * ∏ i, pairing (C i) 1 1 (by simp [hC i]) (a i) (b i) := by
  induction n with
  | zero =>
    refine ⟨1,one_ne_zero,fun a b => ?_⟩
    simp [productOfCurves,curveProductMiddleClass]
  | succ n ih =>
    let Y := productOfCurves (fun i => C i.succ)
    let P := nativeProduct (C 0) Y
    let f := nativeProductFst (C 0) Y
    let g := nativeProductSnd (C 0) Y
    let : PathConnectedSpace (C 0).analyticSpace := integralProjective_analyticPathConnected (C 0)
    let : PathConnectedSpace Y.analyticSpace := integralProjective_analyticPathConnected Y
    let : PathConnectedSpace P.analyticSpace := integralProjective_analyticPathConnected P
    have hY : Y.complexDimension = n + 1 := productOfCurves_complexDimension (fun i => C i.succ) (fun i => hC i.succ)
    have hP : P.complexDimension = 1 + (n + 1) := by rw [show P.complexDimension = _ from nativeProduct_dim (C 0) Y,hC 0,hY]
    obtain ⟨κ,hκ,h⟩ := exists_product_pairing_factor f g (nativeProductPointIso (C 0) Y).hom
      (nativeProductPointIso_fst (C 0) Y) (nativeProductPointIso_snd (C 0) Y)
      (nativeProduct_dim (C 0) Y)
    obtain ⟨κ',hκ',h'⟩ := ih (fun i => C i.succ) (fun i => hC i.succ)
    refine ⟨(-1 : ℚ) ^ (n + 1) * κ * κ',mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hκ) hκ',?_⟩
    intro a b
    let a' := curveProductMiddleClass (n := n) (fun i => C i.succ) (fun i => a i.succ)
    let b' := curveProductMiddleClass (n := n) (fun i => C i.succ) (fun i => b i.succ)
    let c := externalCup (pointsMap f) (pointsMap g) 1 (n + 1)
    let e : 1 + (n + 1) = n + 1 + 1 := by omega
    change pairing P (n + 1 + 1) (n + 1 + 1) (by omega)
      (degreeTransport P e (c (a 0 ⊗ₜ[ℚ] a'))) (degreeTransport P e (c (b 0 ⊗ₜ[ℚ] b'))) = _
    rw [middlePairing_transport P e (by omega) (by omega)]
    rw [h 1 (n+1) 1 (n+1) (by simp [hC 0]) (by omega),mul_one]
    have hfb : pairing Y (n+1) (n+1) (by omega) a' b' =
        κ' * ∏ i : Fin (n+1), pairing (C i.succ) 1 1 (by simp [hC i.succ]) (a i.succ) (b i.succ) :=
      h' _ _
    have hFin : (∏ i : Fin (n+1+1), pairing (C i) 1 1 (by simp [hC i]) (a i) (b i)) =
        pairing (C 0) 1 1 (by simp [hC 0]) (a 0) (b 0) *
          ∏ i : Fin (n+1), pairing (C i.succ) 1 1 (by simp [hC i.succ]) (a i.succ) (b i.succ) :=
      Fin.prod_univ_succ _
    rw [hfb,hFin]
    ring

#print axioms exists_curveProductMiddlePairing_factor

end

end Mumford.Betti
