import MumfordUpstream.BettiProductPairing
import MumfordUpstream.NativeProjectiveProductCycles

/-! The product of degree-one classes on curves is primitive for the
sum of the classes pulled back from the curve factors. -/

namespace Mumford.Betti

open CategoryTheory OAI.AlgebraicGeometry OAI.AlgebraicTopology
open Products.CupCohomology Products.CupCohomologyAlgebra
open Mumford.ExternalCupKoszul Mumford.GeometricCorrespondences
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev cup (X : Variety) (p q : ℕ) :=
  singularCohomologyCup (TopCat.of X.analyticSpace) p q (R := ℚ)

private abbrev unit (X : Variety) := singularCohomologyCupUnit (TopCat.of X.analyticSpace) (R := ℚ)

private abbrev castDegree (X : Variety) {p q : ℕ} (h : p = q) :=
  cohomologyCast (TopCat.toSSet.obj (TopCat.of X.analyticSpace)) (ModuleCat.of ℚ ℚ) h

private theorem castDegree_injective (X : Variety) {p q : ℕ} (h : p = q) :
    Function.Injective (castDegree X h) := by
  subst q
  exact fun _ _ hz => hz

private abbrev exterior (X Y : Variety) (p q : ℕ) :=
  externalCup (pointsMap (nativeProductFst X Y)) (pointsMap (nativeProductSnd X Y)) p q

private theorem exterior_unit_right (X Y : Variety) (l : X.rationalCohomology 2) :
    exterior X Y 2 0 (l ⊗ₜ[ℚ] unit Y) = pullback (nativeProductFst X Y) 2 l := by
  rw [externalCup_tmul]
  change cup (nativeProduct X Y) 2 0 (pullback (nativeProductFst X Y) 2 l)
    (pullback (nativeProductSnd X Y) 0 (unit Y)) = _
  rw [pullback_cupUnit]
  exact cohomologyCup_cupUnit _ _

private theorem exterior_unit_left (X Y : Variety) (l : Y.rationalCohomology 2) :
    exterior X Y 0 2 (unit X ⊗ₜ[ℚ] l) = pullback (nativeProductSnd X Y) 2 l := by
  rw [externalCup_tmul]
  change cup (nativeProduct X Y) 0 2 (pullback (nativeProductFst X Y) 0 (unit X))
    (pullback (nativeProductSnd X Y) 2 l) = _
  rw [pullback_cupUnit]
  exact cohomologyCupUnit_cup (R := ℚ) (TopCat.toSSet.obj (TopCat.of (nativeProduct X Y).analyticSpace))
    (pullback (nativeProductSnd X Y) 2 l)

private theorem cup_sum_pullbacks_exterior_zero (X Y : Variety) (p q : ℕ)
    (a : X.rationalCohomology p) (b : Y.rationalCohomology q)
    (l : X.rationalCohomology 2) (m : Y.rationalCohomology 2)
    (ha : cup X p 2 a l = 0) (hb : cup Y q 2 b m = 0) :
    cup (nativeProduct X Y) (p + q) 2 (exterior X Y p q (a ⊗ₜ[ℚ] b))
      (pullback (nativeProductFst X Y) 2 l + pullback (nativeProductSnd X Y) 2 m) = 0 := by
  let f := pointsMap (nativeProductFst X Y)
  let g := pointsMap (nativeProductSnd X Y)
  have hL := cup_external_mul_external f g p q 2 0 a b l (unit Y)
  have hR := cup_external_mul_external f g p q 0 2 a b (unit X) m
  change castDegree (nativeProduct X Y) _
    (cup (nativeProduct X Y) (p + q) 2 (exterior X Y p q (a ⊗ₜ[ℚ] b))
      (exterior X Y 2 0 (l ⊗ₜ[ℚ] unit Y))) = _ at hL
  change castDegree (nativeProduct X Y) _
    (cup (nativeProduct X Y) (p + q) 2 (exterior X Y p q (a ⊗ₜ[ℚ] b))
      (exterior X Y 0 2 (unit X ⊗ₜ[ℚ] m))) = _ at hR
  have hzL : cup (nativeProduct X Y) (p + q) 2 (exterior X Y p q (a ⊗ₜ[ℚ] b))
      (pullback (nativeProductFst X Y) 2 l) = 0 := by
    rw [← exterior_unit_right]
    apply castDegree_injective (nativeProduct X Y) (add_add_add_comm p q 2 0)
    simpa only [ha, TensorProduct.zero_tmul, map_zero, smul_zero] using hL
  have hzR : cup (nativeProduct X Y) (p + q) 2 (exterior X Y p q (a ⊗ₜ[ℚ] b))
      (pullback (nativeProductSnd X Y) 2 m) = 0 := by
    rw [← exterior_unit_left]
    apply castDegree_injective (nativeProduct X Y) (add_add_add_comm p q 0 2)
    simpa only [hb, TensorProduct.tmul_zero, map_zero, smul_zero] using hR
  rw [map_add, hzL, hzR, add_zero]

def productOfCurves : {n : ℕ} → (Fin (n + 1) → Variety) → Variety
  | 0, C => C 0
  | n + 1, C => nativeProduct (C 0) (productOfCurves (n := n) (fun i => C i.succ))

def curveProductDegreeTwo : {n : ℕ} → (C : Fin (n + 1) → Variety) →
    ((i : Fin (n + 1)) → (C i).rationalCohomology 2) → (productOfCurves C).rationalCohomology 2
  | 0, _, l => l 0
  | n + 1, C, l =>
    let Y := productOfCurves (n := n) (fun i => C i.succ)
    pullback (nativeProductFst (C 0) Y) 2 (l 0) +
      pullback (nativeProductSnd (C 0) Y) 2 (curveProductDegreeTwo (n := n) (fun i => C i.succ) (fun i => l i.succ))

def curveProductMiddleClass : {n : ℕ} → (C : Fin (n + 1) → Variety) →
    ((i : Fin (n + 1)) → (C i).rationalCohomology 1) → (productOfCurves C).rationalCohomology (n + 1)
  | 0, _, a => a 0
  | n + 1, C, a =>
    let Y := productOfCurves (n := n) (fun i => C i.succ)
    castDegree (nativeProduct (C 0) Y) (by omega : 1 + (n + 1) = (n + 1) + 1)
      (exterior (C 0) Y 1 (n + 1) (a 0 ⊗ₜ[ℚ]
        curveProductMiddleClass (n := n) (fun i => C i.succ) (fun i => a i.succ)))

private theorem cup_cast_zero (X : Variety) {p q : ℕ} (hpq : p = q)
    (a : X.rationalCohomology p) (l : X.rationalCohomology 2) (h : cup X p 2 a l = 0) :
    cup X q 2 (castDegree X hpq a) l = 0 := by
  subst q
  exact h

private theorem curve_cup_degree_one_two_zero (X : Variety) (hX : X.complexDimension = 1)
    (a : X.rationalCohomology 1) (l : X.rationalCohomology 2) : cup X 1 2 a l = 0 := by
  let : Subsingleton (X.rationalCohomology 3) := ModuleCat.subsingleton_of_isZero
    (X.singularCohomology_isZero_above_dimension 3 (by omega))
  exact Subsingleton.elim (α := X.rationalCohomology 3) _ _

/-- In particular this applies to the five curve factors of the normalized
cube construction and hence to every subspace of that Künneth component. -/
theorem curveProductMiddleClass_primitive {n : ℕ} (C : Fin (n + 1) → Variety)
    (hC : ∀ i, (C i).complexDimension = 1)
    (a : (i : Fin (n + 1)) → (C i).rationalCohomology 1)
    (l : (i : Fin (n + 1)) → (C i).rationalCohomology 2) :
    cup (productOfCurves C) (n + 1) 2 (curveProductMiddleClass C a) (curveProductDegreeTwo C l) = 0 := by
  induction n with
  | zero => exact curve_cup_degree_one_two_zero (C 0) (hC 0) _ _
  | succ n ih =>
    change cup _ _ 2 (castDegree _ _ _) _ = 0
    apply cup_cast_zero
    exact cup_sum_pullbacks_exterior_zero (C 0) (productOfCurves (n := n) (fun i => C i.succ)) 1 (n + 1)
      (a 0) _ (l 0) _ (curve_cup_degree_one_two_zero (C 0) (hC 0) _ _) (ih _ (fun i => hC i.succ) _ _)

/-- The entire rational multidegree-one exterior subspace is primitive. -/
theorem curveProductMiddleSpan_primitive {n : ℕ} (C : Fin (n + 1) → Variety)
    (hC : ∀ i, (C i).complexDimension = 1) (l : (i : Fin (n + 1)) → (C i).rationalCohomology 2) :
    Submodule.span ℚ (Set.range (curveProductMiddleClass C)) ≤
      ((cup (productOfCurves C) (n + 1) 2).flip (curveProductDegreeTwo C l)).ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact LinearMap.mem_ker.mpr (curveProductMiddleClass_primitive C hC a l)

#print axioms curveProductMiddleClass_primitive
#print axioms curveProductMiddleSpan_primitive

end

end Mumford.Betti
