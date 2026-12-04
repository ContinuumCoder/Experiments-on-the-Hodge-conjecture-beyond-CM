import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The quotient of a localization is the localization of the quotient.
This form retains the actual submonoid in the quotient. -/

namespace Mumford.QuotientLocalization

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

def quotientMap (I : Ideal R) : R ⧸ I →+* S ⧸ I.map (algebraMap R S) :=
  Ideal.quotientMap _ (algebraMap R S) Ideal.le_comap_map

@[simp] theorem quotientMap_mk (I : Ideal R) (x : R) :
    quotientMap (S := S) I (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (algebraMap R S x) := rfl

theorem quotientMap_isLocalization (M : Submonoid R) [IsLocalization M S] (I : Ideal R) :
    let : Algebra (R ⧸ I) (S ⧸ I.map (algebraMap R S)) := (quotientMap (S := S) I).toAlgebra
    IsLocalization (M.map (Ideal.Quotient.mk I)) (S ⧸ I.map (algebraMap R S)) := by
  let J := I.map (algebraMap R S)
  let q := Ideal.Quotient.mk I
  let p := Ideal.Quotient.mk J
  let h : (R ⧸ I) →+* (S ⧸ J) := quotientMap I
  let : Algebra (R ⧸ I) (S ⧸ J) := h.toAlgebra
  refine (isLocalization_iff _ _).mpr ⟨?_,?_,?_⟩
  · rintro ⟨z,⟨d,hd,rfl⟩⟩
    change IsUnit (p (algebraMap R S d))
    exact (IsLocalization.map_units S ⟨d,hd⟩).map p
  · intro a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨⟨c,d⟩,he⟩ := IsLocalization.surj M b
    refine ⟨⟨q c,⟨q d,⟨_,d.property,rfl⟩⟩⟩,?_⟩
    change p b * p (algebraMap R S d) = p (algebraMap R S c)
    rw [← map_mul, he]
  · intro a b hab
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
    change p (algebraMap R S a) = p (algebraMap R S b) at hab
    have hz : p (algebraMap R S (a - b)) = 0 := by rw [map_sub,map_sub,hab,sub_self]
    have hJ : algebraMap R S (a - b) ∈ I.map (algebraMap R S) := Ideal.Quotient.eq_zero_iff_mem.mp hz
    obtain ⟨d,hd,hI⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M S I (a - b)).mp hJ
    refine ⟨⟨q d,⟨d,hd,rfl⟩⟩,?_⟩
    change q d * q a = q d * q b
    apply sub_eq_zero.mp
    rw [← mul_sub, ← map_sub, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hI

#print axioms quotientMap_isLocalization

end
end Mumford.QuotientLocalization
