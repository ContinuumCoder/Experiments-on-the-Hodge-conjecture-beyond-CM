import Mumford.CubicToricRayHeightSections
import Mumford.CubicToricAmpleIdeal
import Mathlib.Algebra.Module.LocalizedModule.Exact

/-! The Laurent model of the native Čech complex carries the
linear structure over the original polynomial base. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory Opposite
open OAI.AlgebraicGeometry.DivisorClass.Chern.Abelian.CechCoordinates

noncomputable section
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

local instance faceBaseAlgebra (S : NewtonFace) : Algebra NewtonAmbientRing (NewtonFaceRing S) :=
  (ambientRingToFace S).toAlgebra

local instance laurentBaseAlgebra : Algebra NewtonAmbientRing LaurentRing := ambientToLaurent.toAlgebra

def faceLaurentLinear (S : NewtonFace) : NewtonFaceRing S →ₗ[NewtonAmbientRing] LaurentRing where
  toFun := rayRingToLaurent S
  map_add' := map_add _
  map_smul' r x := by
    change rayRingToLaurent S (ambientRingToFace S r * x) = ambientToLaurent r * rayRingToLaurent S x
    rw [map_mul]
    exact congrArg (fun a => a * rayRingToLaurent S x) (DFunLike.congr_fun (ambientToLaurent_factor S) r)

def rayHeightLaurentSubmodule (k : RayHeight.RayHeight) (S : NewtonFace) :
    Submodule NewtonAmbientRing LaurentRing :=
  ((RayHeight.toricCoefficientIdeal S k : Submodule (NewtonFaceRing S) (NewtonFaceRing S)).restrictScalars
    NewtonAmbientRing).map (faceLaurentLinear S)

theorem rayHeightLaurentSubmodule_mem (k : RayHeight.RayHeight) (S : NewtonFace) (P : LaurentRing) :
    P ∈ rayHeightLaurentSubmodule k S ↔ RayHeight.laurentThresholdSupports S k P := by
  constructor
  · rintro ⟨Q,hQ,rfl⟩
    exact RayHeight.rayRingToLaurent_coeffIdeal_support S k Q hQ
  · intro hP
    obtain ⟨Q,hQ,h⟩ := RayHeight.exists_coeffIdeal_of_laurent_support S k P hP
    exact ⟨Q,hQ,h⟩

theorem rayHeightLaurentSubmodule_le (k : RayHeight.RayHeight) {S T : NewtonFace} (h : S ≤ T) :
    rayHeightLaurentSubmodule k T ≤ rayHeightLaurentSubmodule k S := by
  intro P hP
  apply (rayHeightLaurentSubmodule_mem k S P).mpr
  exact fun u hu p hp => (rayHeightLaurentSubmodule_mem k T P).mp hP u hu p (h hp)

abbrev LinearNewtonCochain (k : RayHeight.RayHeight) (n : ℕ) :=
  ∀ f : Fin (n+1) → Fin 29, rayHeightLaurentSubmodule k (tupleFace n f)

def linearNewtonDelta (k : RayHeight.RayHeight) (n : ℕ) :
    LinearNewtonCochain k n →ₗ[NewtonAmbientRing] LinearNewtonCochain k (n+1) :=
  LinearMap.pi fun f =>
    ∑ j : Fin (n+2), (-1 : ℤ)^j.val •
      (Submodule.inclusion (rayHeightLaurentSubmodule_le k (tupleFace_delete_le n f j))).comp
        (LinearMap.proj (i := f ∘ j.succAbove))

theorem linearNewtonDelta_coeff (k : RayHeight.RayHeight) (n : ℕ)
    (c : LinearNewtonCochain k n) (f : Fin (n+2) → Fin 29) :
    ((linearNewtonDelta k n c f : LaurentRing)).coeff =
      ∑ j : Fin (n+2), (-1 : ℤ)^j.val • ((c (f ∘ j.succAbove) : LaurentRing)).coeff := by
  simp [linearNewtonDelta,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  have hScalar : (((-1 : ℤ)^j.val : ℤ) : LaurentRing) = (-1 : LaurentRing)^j.val := by
    push_cast
    rfl
  rw [← hScalar,← zsmul_eq_mul]
  let e : LaurentRing ≃+ (LatticeCharacter →₀ ℂ) := AddMonoidAlgebra.coeffAddEquiv
  exact map_zsmul e _ _

abbrev NativeNewtonCochain (k : RayHeight.RayHeight) (n : ℕ) :=
  AbelianCechCochain (RayHeight.coefficientPresheaf k) witnessNewtonMaximalOpens n

def nativeToLinearNewtonCochain (k : RayHeight.RayHeight) (n : ℕ) :
    NativeNewtonCochain k n →+ LinearNewtonCochain k n where
  toFun c f :=
    ⟨AddMonoidAlgebra.ofCoeff (RayHeight.coefficientTupleExpansion k n f (c f)),
      (rayHeightLaurentSubmodule_mem k (tupleFace n f) _).mpr
        (RayHeight.coefficientTupleExpansion_support k n f (c f))⟩
  map_zero' := by
    funext f
    apply Subtype.ext
    apply AddMonoidAlgebra.coeff_injective
    exact map_zero (RayHeight.coefficientTupleExpansion k n f)
  map_add' a b := by
    funext f
    apply Subtype.ext
    apply AddMonoidAlgebra.coeff_injective
    exact map_add (RayHeight.coefficientTupleExpansion k n f) (a f) (b f)

theorem nativeToLinearNewtonCochain_bijective (k : RayHeight.RayHeight) (n : ℕ) :
    Function.Bijective (nativeToLinearNewtonCochain k n) := by
  constructor
  · intro c d h
    funext f
    apply RayHeight.coefficientTupleExpansion_injective k n f
    exact congrArg (fun x : LinearNewtonCochain k n => ((x f : LaurentRing)).coeff) h
  · intro c
    classical
    have he (f : Fin (n+1) → Fin 29) := RayHeight.exists_coefficientTupleExpansion k n f
      ((c f : LaurentRing)).coeff ((rayHeightLaurentSubmodule_mem k (tupleFace n f) _).mp (c f).property)
    choose d hd using he
    refine ⟨d,?_⟩
    funext f
    apply Subtype.ext
    apply AddMonoidAlgebra.coeff_injective
    exact hd f

theorem nativeToLinearNewtonCochain_delta (k : RayHeight.RayHeight) (n : ℕ)
    (c : NativeNewtonCochain k n) :
    nativeToLinearNewtonCochain k (n+1) (abelianCechDelta _ _ n c) =
      linearNewtonDelta k n (nativeToLinearNewtonCochain k n c) := by
  funext f
  apply Subtype.ext
  apply AddMonoidAlgebra.coeff_injective
  rw [linearNewtonDelta_coeff]
  exact RayHeight.coefficientTupleExpansion_delta k n c f

theorem localization_of_linearNewtonCech_exact (k : RayHeight.RayHeight) (n : ℕ)
    (h : Function.Exact (linearNewtonDelta k n) (linearNewtonDelta k (n+1))) (r : NewtonAmbientRing) :
    Function.Exact (LocalizedModule.map (Submonoid.powers r) (linearNewtonDelta k n))
      (LocalizedModule.map (Submonoid.powers r) (linearNewtonDelta k (n+1))) :=
  LocalizedModule.map_exact (Submonoid.powers r) _ _ h

#print axioms nativeToLinearNewtonCochain_delta
#print axioms localization_of_linearNewtonCech_exact

end
end Mumford.Cubic.Toric
