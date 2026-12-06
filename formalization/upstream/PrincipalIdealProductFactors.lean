import Mathlib.RingTheory.Ideal.Maps

/-! Principal products of nonzero ideals admit locally principal factors. -/

namespace MumfordUpstream

private theorem mem_principal_iff {R : Type*} [CommRing R] {a x : R} :
    x ∈ Ideal.span {a} ↔ ∃ r : R, r * a = x := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨r,hr⟩
    exact ⟨r, (mul_comm r a).trans hr.symm⟩
  · rintro ⟨r,hr⟩
    exact ⟨r,hr.symm.trans (mul_comm r a)⟩

/-- If two ideals have nonzero principal product, their first factor
becomes principal after inverting a suitable element outside any given
proper ideal. -/
theorem exists_principal_left_factor_after_inverting {R : Type*} [CommRing R] [IsDomain R]
    (I J p : Ideal R) (hp : p ≠ ⊤) (a : R) (ha : a ≠ 0) (h : I * J = Ideal.span {a}) :
    ∃ (y : R) (_ : y ∈ I) (u : R), u ∉ p ∧
      ∀ {S : Type*} [CommRing S] (f : R →+* S), IsUnit (f u) →
        Ideal.map f I = Ideal.span {f y} := by
  have ex : ∃ y ∈ I, ∃ z ∈ J, ∃ u ∉ p, y * z = u * a := by
    by_contra hn
    have hle : I * J ≤ p * Ideal.span {a} := Ideal.mul_le.mpr fun y hy z hz => by
      have hyz : y * z ∈ Ideal.span {a} := h ▸ Ideal.mul_mem_mul hy hz
      obtain ⟨u, hu⟩ := mem_principal_iff.mp hyz
      have hup : u ∈ p := by
        by_contra hup
        exact hn ⟨y, hy, z, hz, u, hup, hu.symm⟩
      exact Ideal.mem_mul_span_singleton.mpr ⟨u, hup, hu⟩
    have ha' : a ∈ I * J := h.symm ▸ Ideal.subset_span (Set.mem_singleton a)
    obtain ⟨u, hup, hu⟩ := Ideal.mem_mul_span_singleton.mp (hle ha')
    have h1 : u = 1 := mul_right_cancel₀ ha (hu.trans (one_mul a).symm)
    exact hp (Ideal.eq_top_of_isUnit_mem p (h1 ▸ hup) isUnit_one)
  obtain ⟨y, hy, z, hz, u, hup, hu⟩ := ex
  have hu0 : u ≠ 0 := fun he => hup (he ▸ p.zero_mem)
  have hz0 : z ≠ 0 := by
    intro he
    exact (mul_ne_zero hu0 ha) (hu.symm.trans (he.symm ▸ mul_zero y))
  refine ⟨y, hy, u, hup, fun f hf => le_antisymm ?_ ?_⟩
  · apply Ideal.map_le_iff_le_comap.mpr
    intro w hw
    change f w ∈ Ideal.span {f y}
    have hwz : w * z ∈ Ideal.span {a} := h ▸ Ideal.mul_mem_mul hw hz
    obtain ⟨v,hv⟩ := mem_principal_iff.mp hwz
    have e : u * w = v * y := mul_right_cancel₀ hz0 (calc
      (u * w) * z = u * (w * z) := mul_assoc _ _ _
      _ = u * (v * a) := congrArg (u * ·) hv.symm
      _ = v * (u * a) := mul_left_comm _ _ _
      _ = v * (y * z) := congrArg (v * ·) hu.symm
      _ = (v * y) * z := (mul_assoc _ _ _).symm)
    obtain ⟨b,hb⟩ := hf.exists_left_inv
    refine mem_principal_iff.mpr ⟨b * f v,?_⟩
    calc
      (b * f v) * f y = b * (f v * f y) := mul_assoc _ _ _
      _ = b * (f u * f w) := by rw [← map_mul, ← e, map_mul]
      _ = f w := by rw [← mul_assoc, hb, one_mul]
  · exact Ideal.span_le.mpr (by
      intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact Ideal.mem_map_of_mem f hy)

#print axioms exists_principal_left_factor_after_inverting

end MumfordUpstream
