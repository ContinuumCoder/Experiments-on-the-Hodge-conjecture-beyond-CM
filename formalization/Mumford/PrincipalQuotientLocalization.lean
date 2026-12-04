import Mathlib.RingTheory.Localization.Away.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Inverting a polynomial in an affine hypersurface agrees with taking
the same hypersurface in the localized coordinate ring. -/

namespace Mumford.PrincipalQuotientLocalization

noncomputable section

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

abbrev PrincipalQuotient (f : R) := R ⧸ Ideal.span {f}

def principalQuotientMap (f : R) : PrincipalQuotient f →+* PrincipalQuotient (algebraMap R A f) :=
  Ideal.quotientMap _ (algebraMap R A)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Set.mem_singleton _))))

@[simp] theorem principalQuotientMap_mk (f x : R) :
    principalQuotientMap (A := A) f (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (algebraMap R A x) :=
  rfl

private theorem away_denominator (d : R) [IsLocalization.Away d A] (x : A) :
    ∃ (n : ℕ) (r : R), x * (algebraMap R A d)^n = algebraMap R A r := by
  obtain ⟨⟨r,s⟩,hx⟩ := IsLocalization.surj (Submonoid.powers d) x
  obtain ⟨n,hs⟩ := s.property
  exact ⟨n,r,by simpa only [← map_pow, hs] using hx⟩

/-- Quotienting by the actual localized equation keeps exactly the
fractions with powers of the same denominator. -/
theorem principalQuotientMap_isLocalization [IsDomain R] (d f : R) (hd : d ≠ 0)
    [IsLocalization.Away d A] :
    let : Algebra (PrincipalQuotient f) (PrincipalQuotient (algebraMap R A f)) :=
      (principalQuotientMap (A := A) f).toAlgebra
    IsLocalization.Away (Ideal.Quotient.mk (Ideal.span {f}) d)
      (PrincipalQuotient (algebraMap R A f)) := by
  let Q := PrincipalQuotient f
  let B := PrincipalQuotient (algebraMap R A f)
  let q : R →+* Q := Ideal.Quotient.mk _
  let p : A →+* B := Ideal.Quotient.mk _
  let h : Q →+* B := principalQuotientMap f
  let : Algebra Q B := h.toAlgebra
  apply IsLocalization.Away.mk
  · change IsUnit (p (algebraMap R A d))
    exact (IsLocalization.Away.algebraMap_isUnit d).map p
  · intro z
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨n,v,hv⟩ := away_denominator d u
    refine ⟨n,q v,?_⟩
    change p u * (p (algebraMap R A d)) ^ n = p (algebraMap R A v)
    rw [← map_pow, ← map_mul, hv]
  · intro x y hxy
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
    change p (algebraMap R A x) = p (algebraMap R A y) at hxy
    have he : p (algebraMap R A (x - y)) = 0 := by rw [map_sub, map_sub, hxy, sub_self]
    have hi : algebraMap R A (x - y) ∈ Ideal.span {algebraMap R A f} :=
      Ideal.Quotient.eq_zero_iff_mem.mp he
    obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp hi
    obtain ⟨n,v,hv⟩ := away_denominator d u
    have hn : (x - y) * d ^ n = f * v := by
      apply IsLocalization.injective A (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
      rw [map_mul, map_pow, hu, mul_assoc, hv, map_mul]
    have hq := congrArg q hn
    have hqf : q f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [map_mul, map_sub, map_pow, map_mul, hqf, zero_mul, sub_mul, sub_eq_zero] at hq
    refine ⟨n,?_⟩
    change q d ^ n * q x = q d ^ n * q y
    exact (mul_comm _ _).trans (hq.trans (mul_comm _ _))

#print axioms principalQuotientMap_isLocalization

end
end Mumford.PrincipalQuotientLocalization
