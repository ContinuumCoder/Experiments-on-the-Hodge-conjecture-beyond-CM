import Mumford.CubicNewtonRelaxedSectionShift
import Mumford.CubicNativeNewtonCommonScalar

/-! Clearing the extracted monomial identifies the coefficient frames
on every Newton face, including intersections of maximal charts. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.Divisors.LineBundles.Scheme.IdealModule.BundleCycles

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev R (S : NewtonFace) := Γ(witnessNewtonScheme,openFace S)
private abbrev N (h : RayHeight.RayHeight) (S : NewtonFace) := Γ(RayHeight.witnessToricCoefficientModule h,openFace S)

theorem faceCoefficientExpansion_smul (h : RayHeight.RayHeight) (S : NewtonFace)
    (r : R S) (x : N h S) :
    faceCoefficientExpansion h S (r • x) = faceScalarToCommonTorus S r * faceCoefficientExpansion h S x := by
  change faceScalarToCommonTorus S
    (schemeIdealModuleSectionLinear (RayHeight.witnessCoefficientImmersion h) (openFace S) (r • x)) = _
  rw [map_smul,smul_eq_mul,map_mul]
  rfl

private theorem shiftedPoleSection_bijective (h : RayHeight.RayHeight) (S : NewtonFace)
    (a : Fin 29) (ha : S ≤ maximalFace a) (d : ℕ) :
    Function.Bijective (shiftedPoleSection S a ha h d) := by
  let k := shiftedPoleHeight h d
  let u := shiftedPoleCharacter a d
  let m := AddMonoidAlgebra.single u (1 : ℂ)
  let n := AddMonoidAlgebra.single (-u) (1 : ℂ)
  have hm : n*m = 1 := by
    simp [m,n,AddMonoidAlgebra.single_mul_single]
    rfl
  constructor
  · intro x y hxy
    apply RayHeight.toricCoefficientSectionExpansion_injective h S
    have hx : m * faceCoefficientExpansion h S x = m * faceCoefficientExpansion h S y := by
      rw [← shiftedPoleSection_expansion S a ha h d x, ← shiftedPoleSection_expansion S a ha h d y,hxy]
    have hh := congrArg (n * ·) hx
    rw [← mul_assoc,← mul_assoc,hm,one_mul,one_mul] at hh
    exact congrArg AddMonoidAlgebra.coeff hh
  · intro y
    let B := faceCoefficientExpansion k S y
    let C := n*B
    have hC : RayHeight.laurentThresholdSupports S h C := by
      intro w hw p hp
      have hwb : w ∈ (AddMonoidAlgebra.single (-u) 1 * B).coeff.support := hw
      obtain ⟨v,hv,he⟩ := Finset.mem_image.mp
        (AddMonoidAlgebra.support_coeff_single_mul_subset B 1 (-u) hwb)
      have h' := RayHeight.toricCoefficientSectionExpansion_support k S y v hv p hp
      change RayHeight.heightThreshold k p ≤ characterPairing v p at h'
      have hu : characterPairing u p = (d * rayMinimum p : ℕ) :=
        chartHeightCharacter_pairing a _ p ((mem_chartRaySet a p).mp (ha hp))
      rw [← he,characterPairing_add,characterPairing_neg,hu]
      dsimp only [k,shiftedPoleHeight,RayHeight.heightThreshold] at h' ⊢
      push_cast at h' ⊢
      omega
    obtain ⟨x,hx⟩ := RayHeight.exists_toricCoefficientSectionExpansion h S C.coeff hC
    refine ⟨x,RayHeight.toricCoefficientSectionExpansion_injective k S ?_⟩
    have hx' : faceCoefficientExpansion h S x = C := AddMonoidAlgebra.coeff_injective hx
    have hmn : m*n = 1 := (mul_comm m n).trans hm
    have hy := shiftedPoleSection_expansion S a ha h d x
    rw [hx'] at hy
    change faceCoefficientExpansion k S (shiftedPoleSection S a ha h d x) = m * (n*B) at hy
    rw [← mul_assoc,hmn,one_mul] at hy
    exact congrArg AddMonoidAlgebra.coeff hy

def shiftedPoleSectionLinearEquiv (h : RayHeight.RayHeight) (S : NewtonFace)
    (a : Fin 29) (ha : S ≤ maximalFace a) (d : ℕ) : N h S ≃ₗ[R S] N (shiftedPoleHeight h d) S := by
  refine LinearEquiv.ofBijective
    { toFun := shiftedPoleSection S a ha h d
      map_add' := ?_
      map_smul' := ?_ } (shiftedPoleSection_bijective h S a ha d)
  · intro x y
    apply RayHeight.toricCoefficientSectionExpansion_injective (shiftedPoleHeight h d) S
    suffices H : faceCoefficientExpansion _ S (shiftedPoleSection S a ha h d (x+y)) =
        faceCoefficientExpansion _ S (shiftedPoleSection S a ha h d x + shiftedPoleSection S a ha h d y) by
      exact congrArg AddMonoidAlgebra.coeff H
    rw [shiftedPoleSection_expansion]
    have hAdd (k : RayHeight.RayHeight) (v w : N k S) : faceCoefficientExpansion k S (v+w) =
        faceCoefficientExpansion k S v + faceCoefficientExpansion k S w := by
      simp only [faceCoefficientExpansion,map_add,AddMonoidAlgebra.ofCoeff_add]
    rw [hAdd,hAdd,mul_add,shiftedPoleSection_expansion,shiftedPoleSection_expansion]
  · intro r x
    apply RayHeight.toricCoefficientSectionExpansion_injective (shiftedPoleHeight h d) S
    suffices H : faceCoefficientExpansion _ S (shiftedPoleSection S a ha h d (r • x)) =
        faceCoefficientExpansion _ S (r • shiftedPoleSection S a ha h d x) by
      exact congrArg AddMonoidAlgebra.coeff H
    rw [shiftedPoleSection_expansion,faceCoefficientExpansion_smul,faceCoefficientExpansion_smul,
      shiftedPoleSection_expansion]
    exact mul_left_comm _ _ _

#print axioms shiftedPoleSectionLinearEquiv

end
end Mumford.Cubic.Toric
