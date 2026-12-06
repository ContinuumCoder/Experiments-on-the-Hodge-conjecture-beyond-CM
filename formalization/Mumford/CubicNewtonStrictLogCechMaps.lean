import Mumford.CubicNewtonStrictLogCech

/-! Additive maps on the strict logarithmic Newton Čech groups. -/

namespace Mumford.Cubic.Toric

open OAI.AlgebraicGeometry.DivisorClass.Chern.Abelian.CechCoordinates

noncomputable section
set_option maxHeartbeats 1050000
set_option backward.isDefEq.respectTransparency false

private def commonCechValueHom (h : RayHeight.RayHeight) (n : ℕ) (f : Fin (n+1) → Fin 29) :
    NativeNewtonCochain h n →+ LaurentRing where
  toFun x := commonCechValue h n x f
  map_zero' := by simp [commonCechValue]
  map_add' x y := by simp [commonCechValue]

private def commonCechFourHom (n : ℕ) (f : Fin (n+1) → Fin 29) :
    SimpleFourCech n →+ (Fin 5 → LaurentRing) where
  toFun x := commonCechFour n x f
  map_zero' := funext fun k => map_zero (commonCechValueHom (simplePoleHeight k) n f)
  map_add' x y := funext fun k => map_add (commonCechValueHom (simplePoleHeight k) n f) (x k) (y k)

def strictLogCechFourGroup (F : LaurentRing) (n : ℕ) : AddSubgroup (SimpleFourCech n × SimpleFiveCech n) where
  carrier := {s | ∀ f, strictNormalObstruction F (commonCechFour n s.1 f) =
    F * commonCechValue simpleTopHeight n s.2 f}
  zero_mem' := by
    intro f
    change strictNormalObstruction F (commonCechFourHom n f 0) = F * commonCechValueHom simpleTopHeight n f 0
    rw [map_zero,map_zero,map_zero,mul_zero]
  add_mem' := by
    intro x y hx hy f
    change strictNormalObstruction F (commonCechFourHom n f (x.1+y.1)) =
      F * commonCechValueHom simpleTopHeight n f (x.2+y.2)
    rw [map_add,map_add,map_add,mul_add]
    exact congrArg₂ (·+·) (hx f) (hy f)
  neg_mem' := by
    intro x hx f
    change strictNormalObstruction F (commonCechFourHom n f (-x.1)) =
      F * commonCechValueHom simpleTopHeight n f (-x.2)
    rw [map_neg,map_neg,map_neg,mul_neg]
    exact congrArg Neg.neg (hx f)

private def nativeCechDeltaHom (h : RayHeight.RayHeight) (n : ℕ) :
    NativeNewtonCochain h n →+ NativeNewtonCochain h (n+1) where
  toFun := abelianCechDelta (RayHeight.coefficientPresheaf h) witnessNewtonMaximalOpens n
  map_zero' := by funext f; simp [abelianCechDelta]
  map_add' x y := by
    funext f
    simp only [abelianCechDelta,Pi.add_apply,map_add,smul_add,Finset.sum_add_distrib]

def strictLogCechFourDeltaHom (F : LaurentRing) (n : ℕ) :
    strictLogCechFourGroup F n →+ strictLogCechFourGroup F (n+1) where
  toFun s := strictLogCechFour_delta F n s
  map_zero' := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · funext k
      change abelianCechDelta (RayHeight.coefficientPresheaf (simplePoleHeight k)) witnessNewtonMaximalOpens n 0 = 0
      exact map_zero (nativeCechDeltaHom (simplePoleHeight k) n)
    · change abelianCechDelta (RayHeight.coefficientPresheaf simpleTopHeight) witnessNewtonMaximalOpens n 0 = 0
      exact map_zero (nativeCechDeltaHom simpleTopHeight n)
  map_add' x y := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · funext k
      let D := nativeCechDeltaHom (simplePoleHeight k) n
      change D (x.val.1 k + y.val.1 k) = D (x.val.1 k) + D (y.val.1 k)
      exact map_add _ _ _
    · let D := nativeCechDeltaHom simpleTopHeight n
      change D (x.val.2 + y.val.2) = D x.val.2 + D y.val.2
      exact map_add _ _ _

def actualStrictLogCechDifferentialHom (F : LaurentRing) (n : ℕ) :
    strictLogCechFourGroup F n →+ SimpleFiveCech n where
  toFun s := actualStrictLogCechDifferential F n s
  map_zero' := by
    funext f
    apply RayHeight.coefficientTupleExpansion_injective simpleTopHeight n f
    suffices h : commonCechValue simpleTopHeight n
        (actualStrictLogCechDifferential F n (0 : strictLogCechFourGroup F n)) f =
        commonCechValue simpleTopHeight n 0 f by exact congrArg AddMonoidAlgebra.coeff h
    rw [actualStrictLogCechDifferential_coeff]
    change strictExteriorEuler (commonCechFourHom n f 0) - commonCechValueHom simpleTopHeight n f 0 =
      commonCechValueHom simpleTopHeight n f 0
    rw [map_zero,map_zero,map_zero,sub_zero]
  map_add' x y := by
    funext f
    apply RayHeight.coefficientTupleExpansion_injective simpleTopHeight n f
    suffices h : commonCechValue simpleTopHeight n (actualStrictLogCechDifferential F n (x+y)) f =
        commonCechValue simpleTopHeight n
          (actualStrictLogCechDifferential F n x + actualStrictLogCechDifferential F n y) f by
      exact congrArg AddMonoidAlgebra.coeff h
    change commonCechValue simpleTopHeight n (actualStrictLogCechDifferential F n (x+y)) f =
      commonCechValueHom simpleTopHeight n f
        (actualStrictLogCechDifferential F n x + actualStrictLogCechDifferential F n y)
    rw [map_add,actualStrictLogCechDifferential_coeff]
    change strictExteriorEuler (commonCechFourHom n f (x.val.1+y.val.1)) -
      commonCechValueHom simpleTopHeight n f (x.val.2+y.val.2) = _
    rw [map_add,map_add,map_add]
    change _ = commonCechValue simpleTopHeight n (actualStrictLogCechDifferential F n x) f +
      commonCechValue simpleTopHeight n (actualStrictLogCechDifferential F n y) f
    rw [actualStrictLogCechDifferential_coeff,actualStrictLogCechDifferential_coeff]
    change strictExteriorEuler (commonCechFour n x.val.1 f) + strictExteriorEuler (commonCechFour n y.val.1 f) -
      (commonCechValue simpleTopHeight n x.val.2 f + commonCechValue simpleTopHeight n y.val.2 f) = _
    abel

def strictLogCechToRelaxedFourHom (F : LaurentRing) (n : ℕ) :
    strictLogCechFourGroup F n →+ SimpleFourCech n :=
  (AddMonoidHom.fst (SimpleFourCech n) (SimpleFiveCech n)).comp (strictLogCechFourGroup F n).subtype

def strictLogCechToRelaxedFiveHom (F : LaurentRing)
    (hF : ∀ u ∈ F.coeff.support, ∀ p : Fin 11, (rayMinimum p : ℤ) ≤ characterPairing u p)
    (n : ℕ) :
    SimpleFiveCech n →+ NativeNewtonCochain doublePoleHeight n where
  toFun := strictLogCech_toRelaxedFive F hF n
  map_zero' := by
    funext f
    apply RayHeight.coefficientTupleExpansion_injective doublePoleHeight n f
    suffices h : commonCechValue doublePoleHeight n (strictLogCech_toRelaxedFive F hF n 0) f =
        commonCechValue doublePoleHeight n 0 f by exact congrArg AddMonoidAlgebra.coeff h
    rw [strictLogCech_toRelaxedFive_coeff]
    change F * commonCechValueHom simpleTopHeight n f 0 = commonCechValueHom doublePoleHeight n f 0
    rw [map_zero,map_zero,mul_zero]
  map_add' x y := by
    funext f
    apply RayHeight.coefficientTupleExpansion_injective doublePoleHeight n f
    suffices h : commonCechValue doublePoleHeight n (strictLogCech_toRelaxedFive F hF n (x+y)) f =
        commonCechValue doublePoleHeight n
          (strictLogCech_toRelaxedFive F hF n x + strictLogCech_toRelaxedFive F hF n y) f by
      exact congrArg AddMonoidAlgebra.coeff h
    change commonCechValue doublePoleHeight n (strictLogCech_toRelaxedFive F hF n (x+y)) f =
      commonCechValueHom doublePoleHeight n f
        (strictLogCech_toRelaxedFive F hF n x + strictLogCech_toRelaxedFive F hF n y)
    rw [strictLogCech_toRelaxedFive_coeff,map_add]
    change F * commonCechValueHom simpleTopHeight n f (x+y) =
      commonCechValue doublePoleHeight n (strictLogCech_toRelaxedFive F hF n x) f +
      commonCechValue doublePoleHeight n (strictLogCech_toRelaxedFive F hF n y) f
    rw [strictLogCech_toRelaxedFive_coeff,strictLogCech_toRelaxedFive_coeff,map_add,mul_add]
    rfl

#print axioms strictLogCechFourDeltaHom
#print axioms actualStrictLogCechDifferentialHom
#print axioms strictLogCechToRelaxedFourHom
#print axioms strictLogCechToRelaxedFiveHom

end
end Mumford.Cubic.Toric
