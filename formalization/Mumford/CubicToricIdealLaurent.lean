import Mumford.CubicToricThresholdIdeal
import Mathlib.Algebra.MonoidAlgebra.Support

/-! The five actual coefficient ideals have exactly the Laurent
support inequalities used in the Čech calculation. -/

namespace Mumford.Cubic.Toric

noncomputable section
set_option maxHeartbeats 7600000

def canonicalCharacterInclusion (S : NewtonFace) : rayCharacterMonoid S →+ LatticeCharacter where
  toFun u := u.val
  map_zero' := rfl
  map_add' _ _ := rfl

abbrev LaurentRing := AddMonoidAlgebra ℂ LatticeCharacter

def rayRingToLaurent (S : NewtonFace) : NewtonFaceRing S →+* LaurentRing :=
  AddMonoidAlgebra.mapDomainRingHom ℂ (canonicalCharacterInclusion S)

theorem rayRingToLaurent_injective (S : NewtonFace) : Function.Injective (rayRingToLaurent S) :=
  AddMonoidAlgebra.mapDomain_injective Subtype.val_injective

theorem rayRingToLaurent_restrict {S T : NewtonFace} (h : S ≤ T) :
    (rayRingToLaurent S).comp (rayRingRestriction h) = rayRingToLaurent T := by
  unfold rayRingToLaurent rayRingRestriction
  rw [← AddMonoidAlgebra.mapDomainRingHom_comp]
  rfl

def laurentThresholdSupports (S : NewtonFace) (k : Fin 5) (P : LaurentRing) : Prop :=
  ∀ u ∈ P.coeff.support, ∀ p ∈ S.val, rayThreshold k p ≤ characterPairing u p

private theorem rayRingToLaurent_support (S : NewtonFace) (Q : NewtonFaceRing S) :
    ∀ u ∈ (rayRingToLaurent S Q).coeff.support, ∀ p ∈ S.val, 0 ≤ characterPairing u p := by
  classical
  intro u hu p hp
  change u ∈ (Finsupp.mapDomain Subtype.val Q.coeff).support at hu
  obtain ⟨v,_,he⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hu)
  rw [← he]
  exact v.property p hp

theorem rayRingToLaurent_coeffIdeal_support (S : NewtonFace) (k : Fin 5) (Q : NewtonFaceRing S)
    (hQ : Q ∈ toricCoefficientIdeal S k) : laurentThresholdSupports S k (rayRingToLaurent S Q) := by
  classical
  obtain ⟨a,ha⟩ := S.property
  rw [toricCoefficientIdeal_eq S a ha k,Ideal.mem_span_singleton] at hQ
  obtain ⟨R,rfl⟩ := hQ
  intro u hu p hp
  have hTerm : rayRingToLaurent S (thresholdMonomial S a ha k) =
      AddMonoidAlgebra.single (thresholdCharacter a k) 1 := by
    simp [rayRingToLaurent,thresholdMonomial,canonicalCharacterInclusion,thresholdExponent]
  rw [map_mul,hTerm] at hu
  obtain ⟨v,hv,huv⟩ := Finset.mem_image.mp
    (AddMonoidAlgebra.support_coeff_single_mul_subset (rayRingToLaurent S R) 1 (thresholdCharacter a k) hu)
  rw [← huv,characterPairing_add,
    thresholdCharacter_pairing a k p ((mem_chartRaySet a p).mp (ha hp))]
  exact le_add_of_nonneg_right (rayRingToLaurent_support S R v hv p hp)

theorem exists_coeffIdeal_of_laurent_support (S : NewtonFace) (k : Fin 5) (P : LaurentRing)
    (hP : laurentThresholdSupports S k P) :
    ∃ Q ∈ toricCoefficientIdeal S k, rayRingToLaurent S Q = P := by
  classical
  obtain ⟨a,ha⟩ := S.property
  let t := thresholdCharacter a k
  let R : LaurentRing := AddMonoidAlgebra.single (-t) 1 * P
  have hSR : (R.coeff.support : Set LatticeCharacter) ⊆ Set.range (canonicalCharacterInclusion S) := by
    intro u hu
    have hR : u ∈ R.coeff.support := hu
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp
      (AddMonoidAlgebra.support_coeff_single_mul_subset P 1 (-t) hR)
    refine ⟨⟨u,fun p hp => ?_⟩,rfl⟩
    rw [← he,characterPairing_add,characterPairing_neg,
      thresholdCharacter_pairing a k p ((mem_chartRaySet a p).mp (ha hp))]
    have hh := hP v hv p hp
    omega
  let B : NewtonFaceRing S := AddMonoidAlgebra.comapDomain (canonicalCharacterInclusion S)
    Subtype.val_injective R
  have hB : rayRingToLaurent S B = R := AddMonoidAlgebra.mapDomain_comapDomain hSR _
  let E := thresholdMonomial S a ha k
  refine ⟨E*B,?_ ,?_⟩
  · rw [toricCoefficientIdeal_eq S a ha k,Ideal.mem_span_singleton]
    exact dvd_mul_right E B
  · have hE : rayRingToLaurent S E = AddMonoidAlgebra.single t 1 := by
      simp [E,t,rayRingToLaurent,thresholdMonomial,canonicalCharacterInclusion,thresholdExponent]
    rw [map_mul,hB,hE,← mul_assoc,AddMonoidAlgebra.single_mul_single,add_neg_cancel,one_mul]
    change (1 : LaurentRing) * P = P
    exact one_mul P

#print axioms rayRingToLaurent_coeffIdeal_support
#print axioms exists_coeffIdeal_of_laurent_support

end
end Mumford.Cubic.Toric
