import Mumford.CubicEtalePrincipalQuotient
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! Faithfully flat descent of the regularity of each divisor, both on
the ambient ring and modulo the other divisor. -/

namespace Mumford.Cubic

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]

theorem hypersurfaceQuotient_algebraMap_injective_of_faithfullyFlat (g : A) :
    letI := hypersurfaceQuotientAlgebra (A := B) g
    Function.Injective (algebraMap (hypersurfaceRing g) (hypersurfaceRing (algebraMap A B g))) := by
  let := hypersurfaceQuotientAlgebra (A := B) g
  intro x y h
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
  change Ideal.Quotient.mk _ (algebraMap A B x) = Ideal.Quotient.mk _ (algebraMap A B y) at h
  have hsub : algebraMap A B (x-y) ∈ Ideal.span {algebraMap A B g} := by
    rw [map_sub]
    exact Ideal.Quotient.eq.mp h
  rw [← Set.image_singleton, ← Ideal.map_span] at hsub
  have hsub' : x-y ∈ (Ideal.map (algebraMap A B) (Ideal.span {g})).comap (algebraMap A B) := hsub
  rw [Ideal.comap_map_eq_self_of_faithfullyFlat] at hsub'
  exact Ideal.Quotient.eq.mpr hsub'

private theorem isRegular_of_injective_algebraMap {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (h : Function.Injective (algebraMap R S)) (g : R)
    (hg : IsRegular (algebraMap R S g)) : IsRegular g := by
  constructor
  · intro x y hxy
    apply h
    apply hg.left
    simpa only [← map_mul] using congrArg (algebraMap R S) hxy
  · intro x y hxy
    apply h
    apply hg.right
    simpa only [← map_mul] using congrArg (algebraMap R S) hxy

theorem crossingEquation_isRegular_of_faithfullyFlat (g : A) (hg : IsRegular (algebraMap A B g)) :
    IsRegular g := isRegular_of_injective_algebraMap (FaithfulSMul.algebraMap_injective A B) g hg

theorem crossingEquation_regular_mod_other_of_faithfullyFlat (g t : A)
    (h : IsRegular (algebraMap B (hypersurfaceRing (algebraMap A B g)) (algebraMap A B t))) :
    IsRegular (algebraMap A (hypersurfaceRing g) t) := by
  let C := hypersurfaceRing g
  let T := hypersurfaceRing (algebraMap A B g)
  let : Algebra C T := hypersurfaceQuotientAlgebra (A := B) g
  exact isRegular_of_injective_algebraMap (hypersurfaceQuotient_algebraMap_injective_of_faithfullyFlat g)
    (algebraMap A C t) h

/-- Two generators of the same regular principal ideal differ by a unit.
The ambient coordinate ring may have zero divisors. -/
theorem exists_unit_of_regular_principal_eq {R : Type*} [CommRing R]
    (g t : R) (hg : IsRegular g) (h : Ideal.span ({g} : Set R) = Ideal.span {t}) :
    ∃ u : Rˣ, t = (u : R) * g := by
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp
    (h.symm ▸ (Ideal.subset_span (Set.mem_singleton t)))
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp
    (h ▸ (Ideal.subset_span (Set.mem_singleton g)))
  have h1 : u * v = 1 := hg.left (by
    calc
      g * (u*v) = (g*u)*v := (mul_assoc _ _ _).symm
      _ = t*v := congrArg (· * v) hu.symm
      _ = g := hv.symm
      _ = g*1 := (mul_one _).symm)
  exact ⟨⟨u,v,h1,(mul_comm v u).trans h1⟩, hu.trans (mul_comm _ _)⟩

#print axioms hypersurfaceQuotient_algebraMap_injective_of_faithfullyFlat
#print axioms crossingEquation_regular_mod_other_of_faithfullyFlat
#print axioms exists_unit_of_regular_principal_eq

end
end Mumford.Cubic
