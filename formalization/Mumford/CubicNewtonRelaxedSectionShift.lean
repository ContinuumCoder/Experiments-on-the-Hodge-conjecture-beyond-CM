import Mumford.CubicNewtonStrictEquationOverlap
import Mumford.CubicToricRayHeightSections

/-! Multiplying by the extracted Newton monomial turns the local
strict denominator into the original equation. The induced maps on
the actual coefficient sheaves commute with face restrictions. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

abbrev faceCoefficientExpansion (h : RayHeight.RayHeight) (S : NewtonFace)
    (x : Γ(RayHeight.witnessToricCoefficientModule h, openFace S)) : LaurentRing :=
  AddMonoidAlgebra.ofCoeff (RayHeight.toricCoefficientSectionExpansion h S x)

def shiftedPoleHeight (h : RayHeight.RayHeight) (d : ℕ) : RayHeight.RayHeight :=
  fun p => d * rayMinimum p + h p

def shiftedPoleCharacter (a : Fin 29) (d : ℕ) : LatticeCharacter :=
  chartHeightCharacter a (fun p => d * rayMinimum p)

private theorem chartHeightCharacter_nsmul (a : Fin 29) (h : Fin 11 → ℕ) (d : ℕ) :
    chartHeightCharacter a (fun p => d * h p) = d • chartHeightCharacter a h := by
  funext i
  simp only [chartHeightCharacter,chartCharacterOfPowers,Matrix.mulVec,dotProduct,Pi.smul_apply,
    nsmul_eq_mul,Nat.cast_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem shiftedPoleCharacter_support (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a)
    (h : RayHeight.RayHeight) (d : ℕ) (P : LaurentRing)
    (hP : RayHeight.laurentThresholdSupports S h P) :
    RayHeight.laurentThresholdSupports S (shiftedPoleHeight h d)
      ((AddMonoidAlgebra.single (shiftedPoleCharacter a d) 1) * P) := by
  classical
  intro u hu p hp
  obtain ⟨v,hv,huv⟩ := Finset.mem_image.mp
    (AddMonoidAlgebra.support_coeff_single_mul_subset P 1 (shiftedPoleCharacter a d) hu)
  rw [← huv,characterPairing_add,shiftedPoleCharacter,
    chartHeightCharacter_pairing a _ p ((mem_chartRaySet a p).mp (ha hp))]
  simpa only [RayHeight.heightThreshold,shiftedPoleHeight,Nat.cast_add] using
    (add_le_add (le_refl ((d * rayMinimum p : ℕ) : ℤ)) (hP v hv p hp))

private theorem exists_shiftedPoleSection (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a)
    (h : RayHeight.RayHeight) (d : ℕ) (x : Γ(RayHeight.witnessToricCoefficientModule h, openFace S)) :
    ∃ y : Γ(RayHeight.witnessToricCoefficientModule (shiftedPoleHeight h d), openFace S),
      RayHeight.toricCoefficientSectionExpansion (shiftedPoleHeight h d) S y =
        ((AddMonoidAlgebra.single (shiftedPoleCharacter a d) 1) * faceCoefficientExpansion h S x).coeff :=
  RayHeight.exists_toricCoefficientSectionExpansion (shiftedPoleHeight h d) S _
    (shiftedPoleCharacter_support S a ha h d _ (RayHeight.toricCoefficientSectionExpansion_support h S x))

def shiftedPoleSection (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a)
    (h : RayHeight.RayHeight) (d : ℕ) (x : Γ(RayHeight.witnessToricCoefficientModule h, openFace S)) :
    Γ(RayHeight.witnessToricCoefficientModule (shiftedPoleHeight h d), openFace S) :=
  (exists_shiftedPoleSection S a ha h d x).choose

theorem shiftedPoleSection_expansion (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a)
    (h : RayHeight.RayHeight) (d : ℕ) (x : Γ(RayHeight.witnessToricCoefficientModule h, openFace S)) :
    faceCoefficientExpansion (shiftedPoleHeight h d) S (shiftedPoleSection S a ha h d x) =
      (AddMonoidAlgebra.single (shiftedPoleCharacter a d) 1) * faceCoefficientExpansion h S x := by
  apply AddMonoidAlgebra.coeff_injective
  exact (exists_shiftedPoleSection S a ha h d x).choose_spec

theorem shiftedPoleSection_restrict {S T : NewtonFace} (hST : S ≤ T) (a : Fin 29) (ha : T ≤ maximalFace a)
    (h : RayHeight.RayHeight) (d : ℕ) (x : Γ(RayHeight.witnessToricCoefficientModule h, openFace T)) :
    (RayHeight.witnessToricCoefficientModule (shiftedPoleHeight h d)).presheaf.map (homOfLE (openFace_le hST)).op
      (shiftedPoleSection T a ha h d x) =
    shiftedPoleSection S a (hST.trans ha) h d
      ((RayHeight.witnessToricCoefficientModule h).presheaf.map (homOfLE (openFace_le hST)).op x) := by
  apply RayHeight.toricCoefficientSectionExpansion_injective (shiftedPoleHeight h d) S
  rw [RayHeight.toricCoefficientSectionExpansion_restrict _ hST]
  change (faceCoefficientExpansion _ T (shiftedPoleSection T a ha h d x)).coeff =
    (faceCoefficientExpansion _ S (shiftedPoleSection S a (hST.trans ha) h d _)).coeff
  rw [shiftedPoleSection_expansion,shiftedPoleSection_expansion]
  simp only [faceCoefficientExpansion,RayHeight.toricCoefficientSectionExpansion_restrict _ hST]

private theorem laurentCharacter_single_pow (u : LatticeCharacter) (d : ℕ) :
    (AddMonoidAlgebra.single u (1 : ℂ) : LaurentRing)^d = AddMonoidAlgebra.single (d • u) 1 := by
  induction d with
  | zero => rw [pow_zero,zero_nsmul] <;> rfl
  | succ n ih =>
    rw [pow_succ,ih,AddMonoidAlgebra.single_mul_single,one_mul]
    congr 1
    exact (succ_nsmul u n).symm

theorem shiftedPoleSection_overlap (S : NewtonFace) (a b : Fin 29)
    (ha : S ≤ maximalFace a) (hb : S ≤ maximalFace b) (h : RayHeight.RayHeight) (d : ℕ)
    (x y : Γ(RayHeight.witnessToricCoefficientModule h, openFace S))
    (hXY : faceCoefficientExpansion h S y =
      (rayRingToLaurent S ((faceHeightTransition S a b ha hb rayMinimum).val))^d *
        faceCoefficientExpansion h S x) :
    shiftedPoleSection S b hb h d y = shiftedPoleSection S a ha h d x := by
  apply RayHeight.toricCoefficientSectionExpansion_injective (shiftedPoleHeight h d) S
  change (faceCoefficientExpansion _ S (shiftedPoleSection S b hb h d y)).coeff =
    (faceCoefficientExpansion _ S (shiftedPoleSection S a ha h d x)).coeff
  rw [shiftedPoleSection_expansion,shiftedPoleSection_expansion,hXY,← mul_assoc]
  have hCompare := congrArg (fun z => (rayRingToLaurent S z)^d)
    (faceHeightTransition_mul S a b ha hb rayMinimum)
  simp only [map_mul,mul_pow,faceHeightMonomial,rayRingToLaurent,AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single,canonicalCharacterInclusion,faceHeightExponent] at hCompare
  rw [laurentCharacter_single_pow,laurentCharacter_single_pow] at hCompare
  change (AddMonoidAlgebra.single (d • chartHeightCharacter b rayMinimum) 1 : LaurentRing) *
    (rayRingToLaurent S (faceHeightTransition S a b ha hb rayMinimum).val)^d =
      AddMonoidAlgebra.single (d • chartHeightCharacter a rayMinimum) 1 at hCompare
  rw [shiftedPoleCharacter,shiftedPoleCharacter,chartHeightCharacter_nsmul,chartHeightCharacter_nsmul,hCompare]

#print axioms shiftedPoleSection_restrict
#print axioms shiftedPoleSection_overlap

end
end Mumford.Cubic.Toric
