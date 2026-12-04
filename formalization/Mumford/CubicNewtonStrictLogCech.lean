import Mumford.CubicToricRelaxedPole
import Mumford.CubicToricZeroPoleDifferential

/-! In the common Laurent frame the strict logarithmic condition for
a simple-pole four-form is the vanishing of the normal obstruction
after division by the original equation. This presentation gives maps
on the actual Newton coefficient Čech systems. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.DivisorClass.Chern.Abelian.CechCoordinates
open scoped Pointwise

noncomputable section
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

def simpleTopHeight (p : Fin 11) : ℕ := rayMinimum p + zeroPoleHeight 5 p

abbrev SimpleFourCech (n : ℕ) := ∀ k : Fin 5, NativeNewtonCochain (simplePoleHeight k) n
abbrev SimpleFiveCech (n : ℕ) := NativeNewtonCochain simpleTopHeight n

def commonCechValue (h : RayHeight.RayHeight) (n : ℕ) (x : NativeNewtonCochain h n)
    (f : Fin (n+1) → Fin 29) : LaurentRing :=
  AddMonoidAlgebra.ofCoeff (RayHeight.coefficientTupleExpansion h n f (x f))

theorem commonCechValue_delta (h : RayHeight.RayHeight) (n : ℕ) (x : NativeNewtonCochain h n)
    (f : Fin (n+2) → Fin 29) :
    commonCechValue h (n+1) (abelianCechDelta _ _ n x) f =
      ∑ j : Fin (n+2), (-1 : ℤ)^j.val • commonCechValue h n x (f ∘ j.succAbove) := by
  apply AddMonoidAlgebra.coeff_injective
  change RayHeight.coefficientTupleExpansion h (n+1) f ((abelianCechDelta _ _ n x) f) =
    (∑ j : Fin (n+2), (-1 : ℤ)^j.val • commonCechValue h n x (f ∘ j.succAbove)).coeff
  rw [RayHeight.coefficientTupleExpansion_delta]
  let e : LaurentRing ≃+ (LatticeCharacter →₀ ℂ) := AddMonoidAlgebra.coeffAddEquiv
  change _ = e (∑ j : Fin (n+2), (-1 : ℤ)^j.val • commonCechValue h n x (f ∘ j.succAbove))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul]
  rfl

def strictCechEuler (k : Fin 5) (z : LaurentRing) : LaurentRing :=
  AddMonoidAlgebra.ofCoeff (differentiateCoefficient k z.coeff)

private theorem strictCechEuler_add (k : Fin 5) (x y : LaurentRing) :
    strictCechEuler k (x+y) = strictCechEuler k x + strictCechEuler k y := by
  simp only [strictCechEuler,AddMonoidAlgebra.coeff_add,map_add,AddMonoidAlgebra.ofCoeff_add]

def strictExteriorEuler : (Fin 5 → LaurentRing) →+ LaurentRing where
  toFun z := ∑ k, strictCechEuler k (z k)
  map_zero' := by simp [strictCechEuler]
  map_add' x y := by simp only [Pi.add_apply,strictCechEuler_add,Finset.sum_add_distrib]

def strictNormalObstruction (F : LaurentRing) : (Fin 5 → LaurentRing) →+ LaurentRing where
  toFun z := ∑ k, strictCechEuler k F * z k
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]

abbrev commonCechFour (n : ℕ) (Z : SimpleFourCech n) (f : Fin (n+1) → Fin 29) : Fin 5 → LaurentRing :=
  fun k => commonCechValue (simplePoleHeight k) n (Z k) f

def strictLogCechFour (F : LaurentRing) (n : ℕ) :=
  {s : SimpleFourCech n × SimpleFiveCech n // ∀ f,
    strictNormalObstruction F (commonCechFour n s.1 f) = F * commonCechValue simpleTopHeight n s.2 f}

private theorem commonCechFour_delta (n : ℕ) (Z : SimpleFourCech n) (f : Fin (n+2) → Fin 29) :
    commonCechFour (n+1) (fun k => abelianCechDelta _ _ n (Z k)) f =
      ∑ j : Fin (n+2), (-1 : ℤ)^j.val • commonCechFour n Z (f ∘ j.succAbove) := by
  funext k
  change commonCechValue (simplePoleHeight k) (n+1) (abelianCechDelta _ _ n (Z k)) f = _
  rw [commonCechValue_delta]
  simp only [Finset.sum_apply,Pi.smul_apply]

def strictLogCechFour_delta (F : LaurentRing) (n : ℕ) (s : strictLogCechFour F n) :
    strictLogCechFour F (n+1) := by
  refine ⟨⟨fun k => abelianCechDelta _ _ n (s.val.1 k),abelianCechDelta _ _ n s.val.2⟩,?_⟩
  intro f
  rw [commonCechFour_delta, commonCechValue_delta, map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul,s.property (f ∘ j.succAbove)]
  simp only [zsmul_eq_mul]
  ring

private theorem coordinatePairing_at (u : LatticeCharacter) (k : Fin 5) :
    characterPairing u ⟨k.val, by omega⟩ = u k := by
  unfold characterPairing
  have h (i : Fin 5) : ray (⟨k.val,by omega⟩ : Fin 11) i = if k.val = i.val then 1 else 0 :=
    coordinate_ray _ k.isLt i
  simp only [h,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    simp [show k.val ≠ i.val from fun he => hi (Fin.ext he.symm)]
  · simp

private theorem omittedRay_simpleTop (k : Fin 5) :
    rayMinimum ⟨k.val,by omega⟩ = 0 ∧ oldBoundaryOffset k ⟨k.val,by omega⟩ = 0 ∧
      zeroPoleHeight 5 ⟨k.val,by omega⟩ = 1 := by
  revert k
  decide

private theorem simpleTop_otherOffsets (k : Fin 5) (p : Fin 11) (hp : p.val ≠ k.val) :
    oldBoundaryOffset k p = zeroPoleHeight 5 p := by
  revert k p
  decide

private theorem simpleTopEuler_support (S : NewtonFace) (k : Fin 5) (z : LaurentRing)
    (hz : RayHeight.laurentThresholdSupports S (simplePoleHeight k) z) :
    RayHeight.laurentThresholdSupports S simpleTopHeight (strictCechEuler k z) := by
  intro u hu p hp
  have hProd : (((-1 : ℂ)^k.val * (u k : ℂ)) * z.coeff u) ≠ 0 := by
    have he : (strictCechEuler k z).coeff u = ((-1 : ℂ)^k.val * (u k : ℂ)) * z.coeff u := by
      rw [strictCechEuler,AddMonoidAlgebra.coeff_ofCoeff,differentiateCoefficient_apply]
      rfl
    exact he ▸ Finsupp.mem_support_iff.mp hu
  have hZ := hz u (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hProd)) p hp
  have hk : u k ≠ 0 := fun h => hProd (by simp [h])
  by_cases hpk : p.val = k.val
  · have hp' : p = ⟨k.val,by omega⟩ := Fin.ext hpk
    rw [hp',coordinatePairing_at] at hZ ⊢
    obtain ⟨h0,h1,h2⟩ := omittedRay_simpleTop k
    simp only [RayHeight.heightThreshold,simplePoleHeight,simpleTopHeight,h0,h1,h2,zero_add,
      Nat.cast_zero,Nat.cast_one] at hZ ⊢
    omega
  · simpa only [RayHeight.heightThreshold,simplePoleHeight,simpleTopHeight,simpleTop_otherOffsets k p hpk] using hZ

private theorem strictExteriorEuler_support (S : NewtonFace) (Z : Fin 5 → LaurentRing)
    (hZ : ∀ k, RayHeight.laurentThresholdSupports S (simplePoleHeight k) (Z k)) :
    RayHeight.laurentThresholdSupports S simpleTopHeight (strictExteriorEuler Z) := by
  apply (rayHeightLaurentSubmodule_mem simpleTopHeight S _).mp
  change (∑ k : Fin 5, strictCechEuler k (Z k)) ∈ rayHeightLaurentSubmodule simpleTopHeight S
  apply Submodule.sum_mem
  intro k _
  exact (rayHeightLaurentSubmodule_mem simpleTopHeight S _).mpr (simpleTopEuler_support S k _ (hZ k))

private theorem actualStrictLogDifferential_exists (F : LaurentRing) (n : ℕ)
    (s : strictLogCechFour F n) :
    ∃ y : SimpleFiveCech n, ∀ f,
      commonCechValue simpleTopHeight n y f =
        strictExteriorEuler (commonCechFour n s.val.1 f) - commonCechValue simpleTopHeight n s.val.2 f := by
  have h (f : Fin (n+1) → Fin 29) := RayHeight.coefficientTupleExpansion_support simpleTopHeight n f (s.val.2 f)
  have hEuler (f : Fin (n+1) → Fin 29) :
      (strictExteriorEuler (commonCechFour n s.val.1 f)) ∈ rayHeightLaurentSubmodule simpleTopHeight (tupleFace n f) :=
    (rayHeightLaurentSubmodule_mem _ _ _).mpr (strictExteriorEuler_support _ _ (fun k =>
      RayHeight.coefficientTupleExpansion_support (simplePoleHeight k) n f (s.val.1 k f)))
  have hy (f : Fin (n+1) → Fin 29) :
      RayHeight.laurentThresholdSupports (tupleFace n f) simpleTopHeight
        (strictExteriorEuler (commonCechFour n s.val.1 f) - commonCechValue simpleTopHeight n s.val.2 f) :=
    (rayHeightLaurentSubmodule_mem _ _ _).mp (Submodule.sub_mem _ (hEuler f) ((rayHeightLaurentSubmodule_mem _ _ _).mpr (h f)))
  choose y hy using fun f => RayHeight.exists_coefficientTupleExpansion simpleTopHeight n f _ (hy f)
  exact ⟨y,fun f => AddMonoidAlgebra.coeff_injective (hy f)⟩

def actualStrictLogCechDifferential (F : LaurentRing) (n : ℕ) (s : strictLogCechFour F n) : SimpleFiveCech n :=
  (actualStrictLogDifferential_exists F n s).choose

theorem actualStrictLogCechDifferential_coeff (F : LaurentRing) (n : ℕ) (s : strictLogCechFour F n)
    (f : Fin (n+1) → Fin 29) :
    commonCechValue simpleTopHeight n (actualStrictLogCechDifferential F n s) f =
      strictExteriorEuler (commonCechFour n s.val.1 f) - commonCechValue simpleTopHeight n s.val.2 f :=
  (actualStrictLogDifferential_exists F n s).choose_spec f

private theorem exists_strictEulerCech (n : ℕ) (Z : SimpleFourCech n) :
    ∃ E : SimpleFiveCech n, ∀ f, commonCechValue simpleTopHeight n E f =
      strictExteriorEuler (commonCechFour n Z f) := by
  have h (f : Fin (n+1) → Fin 29) := strictExteriorEuler_support (tupleFace n f)
    (commonCechFour n Z f) (fun k => RayHeight.coefficientTupleExpansion_support (simplePoleHeight k) n f (Z k f))
  choose E hE using fun f => RayHeight.exists_coefficientTupleExpansion simpleTopHeight n f _ (h f)
  exact ⟨E, fun f => AddMonoidAlgebra.coeff_injective (hE f)⟩

private theorem commonCechValue_sub (h : RayHeight.RayHeight) (n : ℕ)
    (x y : NativeNewtonCochain h n) (f : Fin (n+1) → Fin 29) :
    commonCechValue h n (x - y) f = commonCechValue h n x f - commonCechValue h n y f := by
  simp [commonCechValue, map_sub]

/-- A four-cochain whose native exterior derivative has simple-top
coefficients defines a member of the strict logarithmic Čech group.
The missing normal quotient is the Euler coefficient minus that derivative. -/
def strictLogCechFourOfNativeDifferential (F : LaurentRing) (n : ℕ)
    (Z : SimpleFourCech n) (D : SimpleFiveCech n)
    (h : ∀ f, ∑ k, (F * strictCechEuler k (commonCechFour n Z f k) -
        strictCechEuler k F * commonCechFour n Z f k) =
      F * commonCechValue simpleTopHeight n D f) : strictLogCechFour F n := by
  let E := (exists_strictEulerCech n Z).choose
  have hE := (exists_strictEulerCech n Z).choose_spec
  refine ⟨⟨Z, E - D⟩, ?_⟩
  intro f
  change strictNormalObstruction F (commonCechFour n Z f) =
    F * commonCechValue simpleTopHeight n (E - D) f
  rw [commonCechValue_sub, hE f, mul_sub]
  have hf := h f
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hf
  change F * strictExteriorEuler (commonCechFour n Z f) - strictNormalObstruction F (commonCechFour n Z f) =
    F * commonCechValue simpleTopHeight n D f at hf
  exact (sub_sub_cancel _ _).symm.trans (congrArg (_ - ·) hf)

theorem actualStrictLogCechDifferential_ofNativeDifferential (F : LaurentRing) (n : ℕ)
    (Z : SimpleFourCech n) (D : SimpleFiveCech n) (h) :
    actualStrictLogCechDifferential F n (strictLogCechFourOfNativeDifferential F n Z D h) = D := by
  funext f
  apply RayHeight.coefficientTupleExpansion_injective simpleTopHeight n f
  suffices hEq : commonCechValue simpleTopHeight n
      (actualStrictLogCechDifferential F n (strictLogCechFourOfNativeDifferential F n Z D h)) f =
      commonCechValue simpleTopHeight n D f by exact congrArg AddMonoidAlgebra.coeff hEq
  rw [actualStrictLogCechDifferential_coeff]
  let E := (exists_strictEulerCech n Z).choose
  change strictExteriorEuler (commonCechFour n Z f) - commonCechValue simpleTopHeight n (E - D) f = _
  rw [commonCechValue_sub, (exists_strictEulerCech n Z).choose_spec f, sub_sub_cancel]

theorem actualStrictLogCechDifferential_delta (F : LaurentRing) (n : ℕ) (s : strictLogCechFour F n) :
    abelianCechDelta _ _ n (actualStrictLogCechDifferential F n s) =
      actualStrictLogCechDifferential F (n+1) (strictLogCechFour_delta F n s) := by
  funext f
  apply RayHeight.coefficientTupleExpansion_injective simpleTopHeight (n+1) f
  suffices h : commonCechValue simpleTopHeight (n+1) (abelianCechDelta _ _ n (actualStrictLogCechDifferential F n s)) f =
      commonCechValue simpleTopHeight (n+1) (actualStrictLogCechDifferential F (n+1) (strictLogCechFour_delta F n s)) f by
    exact congrArg AddMonoidAlgebra.coeff h
  rw [commonCechValue_delta,actualStrictLogCechDifferential_coeff]
  change (∑ j : Fin (n+2), (-1 : ℤ)^j.val • commonCechValue simpleTopHeight n
      (actualStrictLogCechDifferential F n s) (f ∘ j.succAbove)) =
    strictExteriorEuler (commonCechFour (n+1) (fun k => abelianCechDelta _ _ n (s.val.1 k)) f) -
      commonCechValue simpleTopHeight (n+1) (abelianCechDelta _ _ n s.val.2) f
  rw [commonCechFour_delta,commonCechValue_delta,map_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [actualStrictLogCechDifferential_coeff,map_zsmul,smul_sub]

theorem strictLogCech_toRelaxed_coefficientDifferential (F : LaurentRing) (n : ℕ)
    (s : strictLogCechFour F n) (f : Fin (n+1) → Fin 29) :
    F * commonCechValue simpleTopHeight n (actualStrictLogCechDifferential F n s) f =
      ∑ k, (F * strictCechEuler k (commonCechFour n s.val.1 f k) -
        strictCechEuler k F * commonCechFour n s.val.1 f k) := by
  rw [actualStrictLogCechDifferential_coeff,mul_sub,← s.property f]
  change F * (∑ k, strictCechEuler k (commonCechFour n s.val.1 f k)) -
    (∑ k, strictCechEuler k F * commonCechFour n s.val.1 f k) = _
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]

private theorem strictSimpleTop_mul_support (S : NewtonFace) (F x : LaurentRing)
    (hF : ∀ u ∈ F.coeff.support, ∀ p : Fin 11, (rayMinimum p : ℤ) ≤ characterPairing u p)
    (hx : RayHeight.laurentThresholdSupports S simpleTopHeight x) :
    RayHeight.laurentThresholdSupports S doublePoleHeight (F*x) := by
  intro u hu p hp
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset F x hu)
  rw [characterPairing_add]
  have hFa := hF a ha p
  have hxb := hx b hb p hp
  rw [RayHeight.heightThreshold,simpleTopHeight,Nat.cast_add] at hxb
  rw [RayHeight.heightThreshold,doublePoleHeight,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  omega

private theorem strictLogCech_toRelaxedFive_exists (F : LaurentRing)
    (hF : ∀ u ∈ F.coeff.support, ∀ p : Fin 11, (rayMinimum p : ℤ) ≤ characterPairing u p)
    (n : ℕ) (x : SimpleFiveCech n) :
    ∃ y : NativeNewtonCochain doublePoleHeight n, ∀ f,
      commonCechValue doublePoleHeight n y f = F * commonCechValue simpleTopHeight n x f := by
  have hy (f : Fin (n+1) → Fin 29) : RayHeight.laurentThresholdSupports (tupleFace n f) doublePoleHeight
      (F * commonCechValue simpleTopHeight n x f) :=
    strictSimpleTop_mul_support _ _ _ hF (RayHeight.coefficientTupleExpansion_support simpleTopHeight n f (x f))
  choose y hy using fun f => RayHeight.exists_coefficientTupleExpansion doublePoleHeight n f _ (hy f)
  exact ⟨y,fun f => AddMonoidAlgebra.coeff_injective (hy f)⟩

def strictLogCech_toRelaxedFive (F : LaurentRing)
    (hF : ∀ u ∈ F.coeff.support, ∀ p : Fin 11, (rayMinimum p : ℤ) ≤ characterPairing u p)
    (n : ℕ) (x : SimpleFiveCech n) : NativeNewtonCochain doublePoleHeight n :=
  (strictLogCech_toRelaxedFive_exists F hF n x).choose

theorem strictLogCech_toRelaxedFive_coeff (F : LaurentRing)
    (hF : ∀ u ∈ F.coeff.support, ∀ p : Fin 11, (rayMinimum p : ℤ) ≤ characterPairing u p)
    (n : ℕ) (x : SimpleFiveCech n) (f : Fin (n+1) → Fin 29) :
    commonCechValue doublePoleHeight n (strictLogCech_toRelaxedFive F hF n x) f =
      F * commonCechValue simpleTopHeight n x f :=
  (strictLogCech_toRelaxedFive_exists F hF n x).choose_spec f

theorem strictLogCech_toRelaxedFive_delta (F : LaurentRing)
    (hF : ∀ u ∈ F.coeff.support, ∀ p : Fin 11, (rayMinimum p : ℤ) ≤ characterPairing u p)
    (n : ℕ) (x : SimpleFiveCech n) :
    abelianCechDelta _ _ n (strictLogCech_toRelaxedFive F hF n x) =
      strictLogCech_toRelaxedFive F hF (n+1) (abelianCechDelta _ _ n x) := by
  funext f
  apply RayHeight.coefficientTupleExpansion_injective doublePoleHeight (n+1) f
  suffices h : commonCechValue doublePoleHeight (n+1) (abelianCechDelta _ _ n
        (strictLogCech_toRelaxedFive F hF n x)) f =
      commonCechValue doublePoleHeight (n+1) (strictLogCech_toRelaxedFive F hF (n+1)
        (abelianCechDelta _ _ n x)) f by
    exact congrArg AddMonoidAlgebra.coeff h
  rw [commonCechValue_delta,strictLogCech_toRelaxedFive_coeff,commonCechValue_delta,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [strictLogCech_toRelaxedFive_coeff]
  simp only [zsmul_eq_mul]
  ring

theorem strictLogCech_relaxedFive_after_differential (F : LaurentRing)
    (hF : ∀ u ∈ F.coeff.support, ∀ p : Fin 11, (rayMinimum p : ℤ) ≤ characterPairing u p)
    (n : ℕ) (s : strictLogCechFour F n) (f : Fin (n+1) → Fin 29) :
    commonCechValue doublePoleHeight n
      (strictLogCech_toRelaxedFive F hF n (actualStrictLogCechDifferential F n s)) f =
      ∑ k, (F * strictCechEuler k (commonCechFour n s.val.1 f k) -
        strictCechEuler k F * commonCechFour n s.val.1 f k) := by
  rw [strictLogCech_toRelaxedFive_coeff,strictLogCech_toRelaxed_coefficientDifferential]

theorem strictLogCechFour_projection_injective (F : LaurentRing) (hF : IsRegular F) (n : ℕ) :
    Function.Injective fun s : strictLogCechFour F n => s.val.1 := by
  intro x y h
  apply Subtype.ext
  refine Prod.ext h ?_
  funext f
  apply RayHeight.coefficientTupleExpansion_injective simpleTopHeight n f
  suffices he : commonCechValue simpleTopHeight n x.val.2 f = commonCechValue simpleTopHeight n y.val.2 f by
    exact congrArg AddMonoidAlgebra.coeff he
  apply hF.left
  change F * commonCechValue simpleTopHeight n x.val.2 f =
    F * commonCechValue simpleTopHeight n y.val.2 f
  exact (x.property f).symm.trans
    ((congrArg (fun Z => strictNormalObstruction F (commonCechFour n Z f)) h).trans (y.property f))

#print axioms actualStrictLogCechDifferential_delta
#print axioms strictLogCech_toRelaxed_coefficientDifferential
#print axioms strictLogCech_toRelaxedFive_delta
#print axioms strictLogCech_relaxedFive_after_differential
#print axioms strictLogCechFour_projection_injective

end
end Mumford.Cubic.Toric
