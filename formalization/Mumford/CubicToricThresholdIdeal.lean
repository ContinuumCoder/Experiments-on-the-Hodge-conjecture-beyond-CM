import Mumford.CubicToricSchemeCover

/-! Effective principal ideals for the toric four-form coefficient
modules. On overlaps the local equations differ by an actual unit. -/

namespace Mumford.Cubic.Toric

open Matrix
open scoped Matrix

noncomputable section
set_option maxHeartbeats 5600000

def thresholdCharacter (a : Fin 29) (k : Fin 5) : LatticeCharacter :=
  chartCharacterOfPowers a (fun i => rayThreshold k ((chart a).point i))

theorem thresholdCharacter_pairing (a : Fin 29) (k : Fin 5) (p : Fin 11)
    (hp : rayInChart p a) : characterPairing (thresholdCharacter a k) p = rayThreshold k p := by
  obtain ⟨i,hi⟩ := hp
  rw [hi,← chartCharacterPowers_eq_pairing,thresholdCharacter,chartCharacterPowers_characterOfPowers]

def thresholdExponent (S : NewtonFace) (a : Fin 29) (hS : S ≤ maximalFace a) (k : Fin 5) :
    rayCharacterMonoid S :=
  ⟨thresholdCharacter a k,fun p hp => by
    rw [thresholdCharacter_pairing a k p ((mem_chartRaySet a p).mp (hS hp))]
    exact add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)⟩

def thresholdMonomial (S : NewtonFace) (a : Fin 29) (hS : S ≤ maximalFace a) (k : Fin 5) :
    NewtonFaceRing S := AddMonoidAlgebra.single (thresholdExponent S a hS k) 1

theorem characterPairing_add (u v : LatticeCharacter) (p : Fin 11) :
    characterPairing (u+v) p = characterPairing u p + characterPairing v p := by
  simp only [characterPairing,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem characterPairing_neg (u : LatticeCharacter) (p : Fin 11) :
    characterPairing (-u) p = -characterPairing u p := by
  simp only [characterPairing,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]

theorem characterPairing_sub (u v : LatticeCharacter) (p : Fin 11) :
    characterPairing (u-v) p = characterPairing u p - characterPairing v p := by
  rw [sub_eq_add_neg,characterPairing_add,characterPairing_neg,sub_eq_add_neg]

private theorem ideal_span_eq_of_equal_on_rays (S : NewtonFace) (u v : rayCharacterMonoid S)
    (h : ∀ p ∈ S.val, characterPairing u.val p = characterPairing v.val p) :
    Ideal.span ({AddMonoidAlgebra.single u (1 : ℂ)} : Set (NewtonFaceRing S)) =
      Ideal.span {AddMonoidAlgebra.single v (1 : ℂ)} := by
  have hDvd (u v : rayCharacterMonoid S) (h : ∀ p ∈ S.val,
      characterPairing v.val p ≤ characterPairing u.val p) :
      AddMonoidAlgebra.single v (1 : ℂ) ∣ AddMonoidAlgebra.single u (1 : ℂ) := by
    let d : rayCharacterMonoid S := ⟨u.val-v.val,fun p hp => by
      rw [characterPairing_sub]
      exact sub_nonneg.mpr (h p hp)⟩
    refine ⟨AddMonoidAlgebra.single d 1,?_⟩
    have he : v+d = u := Subtype.ext (add_sub_cancel _ _)
    rw [AddMonoidAlgebra.single_mul_single,he,mul_one]
  apply le_antisymm
  · rw [Ideal.span_le,Set.singleton_subset_iff]
    exact Ideal.mem_span_singleton.mpr (hDvd u v (fun p hp => (h p hp).ge))
  · rw [Ideal.span_le,Set.singleton_subset_iff]
    exact Ideal.mem_span_singleton.mpr (hDvd v u (fun p hp => (h p hp).le))

/-- The monomials defined in any two charts generate the same ideal on
their common ray face. -/
theorem thresholdMonomial_ideal_independent (S : NewtonFace) (a b : Fin 29)
    (ha : S ≤ maximalFace a) (hb : S ≤ maximalFace b) (k : Fin 5) :
    Ideal.span ({thresholdMonomial S a ha k} : Set (NewtonFaceRing S)) =
      Ideal.span {thresholdMonomial S b hb k} := by
  apply ideal_span_eq_of_equal_on_rays
  intro p hp
  change characterPairing (thresholdCharacter a k) p = characterPairing (thresholdCharacter b k) p
  rw [thresholdCharacter_pairing a k p ((mem_chartRaySet a p).mp (ha hp)),
      thresholdCharacter_pairing b k p ((mem_chartRaySet b p).mp (hb hp))]

def toricCoefficientIdeal (S : NewtonFace) (k : Fin 5) : Ideal (NewtonFaceRing S) :=
  Ideal.span {thresholdMonomial S S.property.choose S.property.choose_spec k}

theorem toricCoefficientIdeal_eq (S : NewtonFace) (a : Fin 29) (ha : S ≤ maximalFace a) (k : Fin 5) :
    toricCoefficientIdeal S k = Ideal.span {thresholdMonomial S a ha k} :=
  thresholdMonomial_ideal_independent S _ _ _ ha k

theorem toricCoefficientIdeal_restrict {S T : NewtonFace} (h : S ≤ T) (k : Fin 5) :
    (toricCoefficientIdeal T k).map (rayRingRestriction h) = toricCoefficientIdeal S k := by
  obtain ⟨a,ha⟩ := T.property
  rw [toricCoefficientIdeal_eq T a ha,toricCoefficientIdeal_eq S a (h.trans ha),Ideal.map_span,Set.image_singleton]
  simp only [rayRingRestriction,thresholdMonomial,AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single]
  rfl

#print axioms toricCoefficientIdeal_restrict

end
end Mumford.Cubic.Toric
