import MumfordUpstream.GenericMultisection
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Data.Set.Countable

/-! A parameter outside the countably many nondominant cycle families
on the affine parameter line. -/

namespace Mumford.GenericMultisection

open AlgebraicGeometry CategoryTheory Polynomial Set

noncomputable section

private abbrev S := Spec (.of ℂ[X])

/-- The point of the actual parameter line defined by evaluation at (z). -/
def complexParameter (z : ℂ) : S :=
  PrimeSpectrum.comap (Polynomial.evalRingHom z) (⊥ : PrimeSpectrum ℂ)

/-- A proper algebraic closed set on the parameter line misses all but
finitely many complex points. -/
theorem finite_complexParameters_mem_closed (Z : Set S) (hZ : IsClosed Z)
    (hη : genericPoint S ∉ Z) : {z | complexParameter z ∈ Z}.Finite := by
  rw [genericPoint_eq_bot_of_affine] at hη
  obtain ⟨J,hJ⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Z).mp hZ
  have hJη : ¬ (J : Set ℂ[X]) ⊆ (⊥ : Ideal ℂ[X]) := by
    intro h
    exact hη (hJ.symm ▸ h)
  obtain ⟨P,hP,hP₀⟩ := Set.not_subset.mp hJη
  have hPne : P ≠ 0 := by
    intro h
    exact hP₀ (h.symm ▸ Ideal.zero_mem _)
  refine ((P.roots.toFinset).finite_toSet).subset ?_
  intro z hz
  change complexParameter z ∈ Z at hz
  rw [hJ] at hz
  have h : P ∈ (complexParameter z).asIdeal := hz hP
  have hzero : P.eval z = 0 := Ideal.mem_bot.mp h
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr hzero)

/-- On any nonempty principal open of the original parameter line one
can choose a complex value lying on none of the nondominant parameter
schemes. Properness turns membership in the closure of an image into
membership in the image itself. -/
theorem exists_complexParameter_in_only_dominating_families
    {I : Type} [Countable I] (M : I → Scheme.{0}) (f : ∀ i, M i ⟶ S)
    [∀ i, IsProper (f i)] (g : ℂ[X]) (hg : g ≠ 0) :
    ∃ z : ℂ, g.eval z ≠ 0 ∧
      ∀ i, complexParameter z ∈ range (f i) → genericPoint S ∈ range (f i) := by
  classical
  let Z (i : I) : Set ℂ :=
    {z | complexParameter z ∈ range (f i) ∧ genericPoint S ∉ range (f i)}
  have hZ (i : I) : (Z i).Countable := by
    by_cases h : genericPoint S ∈ range (f i)
    · exact Set.countable_empty.mono (fun _ ⟨_,hn⟩ => False.elim (hn h))
    · have hc : IsClosed (range (f i)) := by
        rw [← image_univ]
        exact (f i).isClosedMap _ isClosed_univ
      exact ((finite_complexParameters_mem_closed _ hc h).subset
        (fun (z : ℂ) (hz : z ∈ Z i) => hz.1)).countable
  let U : Set ℂ := {z | g.eval z = 0} ∪ ⋃ i, Z i
  have hgRoots : {z | g.eval z = 0}.Finite := by
    refine (g.roots.toFinset.finite_toSet).subset (fun z hz => ?_)
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg).mpr hz)
  have hU : U.Countable := hgRoots.countable.union (Set.countable_iUnion hZ)
  have hne : U ≠ univ := fun h => not_countable_complex (h ▸ hU)
  obtain ⟨z,hz⟩ := Set.nonempty_compl.mpr hne
  refine ⟨z,fun hg0 => hz (Or.inl hg0),fun i hi => ?_⟩
  by_contra hη
  exact hz (Or.inr (mem_iUnion.mpr ⟨i,hi,hη⟩))

#print axioms exists_complexParameter_in_only_dominating_families

end

end Mumford.GenericMultisection
