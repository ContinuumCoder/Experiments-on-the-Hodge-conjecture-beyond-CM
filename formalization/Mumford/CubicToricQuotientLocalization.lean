import Mumford.CubicToricThresholdIdeal
import Mathlib.RingTheory.Localization.Ideal

/-! The compatible principal ideals give a diagram of closed affine
subschemes. Their restriction maps are the corresponding principal
opens by an explicit quotient-localization argument. -/

namespace Mumford.Cubic.Toric

noncomputable section
set_option maxHeartbeats 6200000

theorem quotient_away_of_map_eq {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (r : R) [IsLocalization.Away r S] (I : Ideal R) (J : Ideal S)
    (h : I.map (algebraMap R S) = J) :
    let q := Ideal.quotientMap J (algebraMap R S) (Ideal.map_le_iff_le_comap.mp h.le)
    letI : Algebra (R ⧸ I) (S ⧸ J) := q.toAlgebra
    IsLocalization.Away (Ideal.Quotient.mk I r) (S ⧸ J) := by
  let q := Ideal.quotientMap J (algebraMap R S) (Ideal.map_le_iff_le_comap.mp h.le)
  let qr := Ideal.Quotient.mk I
  let qs := Ideal.Quotient.mk J
  have hq (a : R) : q (qr a) = qs (algebraMap R S a) := Ideal.quotientMap_mk
  letI : Algebra (R ⧸ I) (S ⧸ J) := q.toAlgebra
  have hUnit : IsUnit (q (qr r)) := by
    let d : Submonoid.powers r := ⟨r,⟨1,by simp⟩⟩
    rw [hq]
    exact (IsLocalization.map_units S d).map qs.toMonoidHom
  apply IsLocalization.Away.mk _ hUnit
  · intro y
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective (I := J) y
    obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj r z
    refine ⟨n,qr a,?_⟩
    change qs z*q (qr r)^n = q (qr a)
    rw [hq,hq,← qs.map_pow,← qs.map_mul,ha]
  · intro a b he
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective (I := I) a
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective (I := I) b
    change q (qr x) = q (qr y) at he
    rw [hq,hq] at he
    have hz : qs (algebraMap R S (x-y)) = 0 := by rw [map_sub,map_sub,he,sub_self]
    have hm : algebraMap R S (x-y) ∈ I.map (algebraMap R S) := by
      rw [h]
      exact Ideal.Quotient.eq_zero_iff_mem.mp hz
    obtain ⟨s,⟨n,hs⟩,hm'⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers r) S I (x-y)).mp hm
    change r^n = s at hs
    refine ⟨n,?_⟩
    rw [← sub_eq_zero,← mul_sub,← map_sub,← map_pow,← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa only [hs] using hm')

abbrev CoefficientQuotient (S : NewtonFace) (k : Fin 5) := NewtonFaceRing S ⧸ toricCoefficientIdeal S k

def coefficientQuotientRestriction {S T : NewtonFace} (h : S ≤ T) (k : Fin 5) :
    CoefficientQuotient T k →+* CoefficientQuotient S k :=
  Ideal.quotientMap _ (rayRingRestriction h) (Ideal.map_le_iff_le_comap.mp (toricCoefficientIdeal_restrict h k).le)

theorem coefficientQuotientRestriction_away (a : Fin 29) {S T : NewtonFace} (h : S ≤ T)
    (hT : T ≤ maximalFace a) (k : Fin 5) :
    letI : Algebra (CoefficientQuotient T k) (CoefficientQuotient S k) := (coefficientQuotientRestriction h k).toAlgebra
    IsLocalization.Away (Ideal.Quotient.mk (toricCoefficientIdeal T k) (rayFaceDenominator a S T hT))
      (CoefficientQuotient S k) := by
  letI : Algebra (NewtonFaceRing T) (NewtonFaceRing S) := (rayRingRestriction h).toAlgebra
  letI := rayRingRestriction_away a h hT
  exact quotient_away_of_map_eq _ _ _ (toricCoefficientIdeal_restrict h k)

#print axioms coefficientQuotientRestriction_away

end
end Mumford.Cubic.Toric
