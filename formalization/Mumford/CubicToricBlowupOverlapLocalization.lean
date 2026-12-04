import Mumford.CubicToricBlowupCover

/-! The vertex ratio on a Newton chart vanishes precisely along
its rays absent from the second chart. Its localization is the
common ray-face ring. -/

namespace Mumford.Cubic.Toric

open CategoryTheory AlgebraicGeometry

noncomputable section
set_option maxHeartbeats 8200000
set_option backward.isDefEq.respectTransparency false

abbrev ampleCommonFace (a b : Fin 29) := faceInter (maximalFace a) (maximalFace b)

private theorem pairing_sub (u v : LatticeCharacter) (p : Fin 11) :
    characterPairing (u - v) p = characterPairing u p - characterPairing v p := by
  simp [characterPairing,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

private theorem ratioPairing_zero_or_pos (a b : Fin 29) (p : Fin 11)
    (hp : p ∈ (maximalFace a).val) :
    if p ∈ (ampleCommonFace a b).val then
      characterPairing (ampleRatioExponent a (Sum.inl b)).val p = 0
    else 1 ≤ characterPairing (ampleRatioExponent a (Sum.inl b)).val p := by
  have ha : rayInChart p a := (mem_chartRaySet a p).mp hp
  have hs := ampleVertex_support a p
  have ht := ampleVertex_support b p
  simp only [if_pos ha] at hs
  change if p ∈ (ampleCommonFace a b).val then
      characterPairing (ampleVertexCharacter b - ampleVertexCharacter a) p = 0
    else 1 ≤ characterPairing (ampleVertexCharacter b - ampleVertexCharacter a) p
  rw [pairing_sub,hs]
  by_cases h : p ∈ (ampleCommonFace a b).val
  · have hb : rayInChart p b := (mem_chartRaySet b p).mp ((Finset.mem_inter.mp h).2)
    simp only [if_pos h,if_pos hb] at *
    omega
  · have hb : ¬ rayInChart p b := fun hb => h (Finset.mem_inter.mpr ⟨hp,(mem_chartRaySet b p).mpr hb⟩)
    simp only [if_neg h,if_neg hb] at *
    omega

private def overlapDenominatorExponent (a b : Fin 29) : rayCharacterMonoid (maximalFace a) :=
  (rayMonoidFaceEquiv a (maximalFace a) le_rfl).symm
    (genericFaceEquation a (faceIndices a (ampleCommonFace a b)) (faceIndices a (maximalFace a)))

private theorem rayFaceDenominator_monomial (a b : Fin 29) :
    rayFaceDenominator a (ampleCommonFace a b) (maximalFace a) le_rfl =
      AddMonoidAlgebra.single (overlapDenominatorExponent a b) 1 := by
  simp [rayFaceDenominator,rayRingFaceEquiv,faceMonomial,overlapDenominatorExponent]

private theorem overlapDenominatorPairing (a b : Fin 29) (p : Fin 11)
    (hp : p ∈ (maximalFace a).val) :
    characterPairing (overlapDenominatorExponent a b).val p =
      if p ∈ (ampleCommonFace a b).val then 0 else 1 := by
  obtain ⟨i,hi⟩ := (mem_chartRaySet a p).mp hp
  subst p
  rw [← chartCharacterPowers_eq_pairing]
  change chartCharacterPowers a (localizationCharacter a (faceIndices a (ampleCommonFace a b))) i = _
  rw [chartCharacterPowers_localization]
  simp only [mem_faceIndices]

private theorem monomial_dvd_of_pairing {S : NewtonFace} (u v : rayCharacterMonoid S)
    (h : ∀ p ∈ S.val, characterPairing u.val p ≤ characterPairing v.val p) :
    AddMonoidAlgebra.single u (1 : ℂ) ∣ AddMonoidAlgebra.single v 1 := by
  let w : rayCharacterMonoid S := ⟨v.val - u.val,fun p hp => by
    rw [pairing_sub]
    exact sub_nonneg.mpr (h p hp)⟩
  refine ⟨AddMonoidAlgebra.single w 1, ?_⟩
  rw [AddMonoidAlgebra.single_mul_single,one_mul]
  have hs : u + w = v := by
    apply Subtype.ext
    change u.val + (v.val - u.val) = v.val
    abel
  rw [hs]

private theorem denominator_dvd_ratio (a b : Fin 29) :
    rayFaceDenominator a (ampleCommonFace a b) (maximalFace a) le_rfl ∣
      ampleRatioElement a (Sum.inl b) := by
  rw [rayFaceDenominator_monomial]
  apply monomial_dvd_of_pairing
  intro p hp
  rw [overlapDenominatorPairing a b p hp]
  have h := ratioPairing_zero_or_pos a b p hp
  by_cases hs : p ∈ (ampleCommonFace a b).val <;> simp [hs] at h ⊢ <;> omega

private theorem ratio_dvd_denominator_pow (a b : Fin 29) :
    ∃ n : ℕ, ampleRatioElement a (Sum.inl b) ∣
      (rayFaceDenominator a (ampleCommonFace a b) (maximalFace a) le_rfl)^n := by
  let N := ∑ p : Fin 11, (characterPairing (ampleRatioExponent a (Sum.inl b)).val p).toNat
  refine ⟨N, ?_⟩
  rw [rayFaceDenominator_monomial,AddMonoidAlgebra.single_pow,one_pow]
  apply monomial_dvd_of_pairing
  intro p hp
  have hpN := Finset.single_le_sum
    (f := fun p => (characterPairing (ampleRatioExponent a (Sum.inl b)).val p).toNat)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  change _ ≤ N at hpN
  have hPair : characterPairing (N • overlapDenominatorExponent a b).val p =
      (N : ℤ) * characterPairing (overlapDenominatorExponent a b).val p := by
    change characterPairing (N • (overlapDenominatorExponent a b).val) p = _
    simp only [characterPairing,Pi.smul_apply,nsmul_eq_mul,mul_assoc,Finset.mul_sum]
  rw [hPair,overlapDenominatorPairing a b p hp]
  have h := ratioPairing_zero_or_pos a b p hp
  by_cases hs : p ∈ (ampleCommonFace a b).val
  · simp [hs] at h ⊢
    omega
  · simp [hs]
    omega

theorem ampleCommonFace_awayRatio (a b : Fin 29) :
    letI : Algebra (AmpleChartRing a) (NewtonFaceRing (ampleCommonFace a b)) :=
      (rayRingRestriction (faceInter_le_left (maximalFace a) (maximalFace b))).toAlgebra
    IsLocalization.Away (ampleRatioElement a (Sum.inl b)) (NewtonFaceRing (ampleCommonFace a b)) := by
  let S := ampleCommonFace a b
  let h : S ≤ maximalFace a := faceInter_le_left _ _
  let f := rayRingRestriction h
  let d := rayFaceDenominator a S (maximalFace a) le_rfl
  let r := ampleRatioElement a (Sum.inl b)
  letI := f.toAlgebra
  letI : IsLocalization.Away d (NewtonFaceRing S) := rayRingRestriction_away a h le_rfl
  obtain ⟨N,hN⟩ := ratio_dvd_denominator_pow a b
  have hd : IsUnit (f d) := IsLocalization.Away.algebraMap_isUnit d
  have hr : IsUnit (f r) := isUnit_of_dvd_unit (map_dvd f hN) (by
    rw [map_pow]
    exact hd.pow N)
  obtain ⟨c,hc⟩ := denominator_dvd_ratio a b
  have hrEq : r = d * c := hc
  apply IsLocalization.Away.mk r hr
  · intro y
    obtain ⟨n,u,hu⟩ := IsLocalization.Away.surj d y
    refine ⟨n,u*c^n,?_⟩
    change y * f r ^ n = f (u*c^n)
    rw [hrEq,map_mul,mul_pow,← mul_assoc]
    change y * f d ^ n = f u at hu
    rw [hu,map_mul,map_pow]
  · intro x y hxy
    obtain ⟨n,hn⟩ := IsLocalization.Away.exists_of_eq d hxy
    refine ⟨n,?_⟩
    rw [hrEq,mul_pow, mul_comm (d^n),mul_assoc,mul_assoc,hn]

#print axioms ampleCommonFace_awayRatio

end
end Mumford.Cubic.Toric
