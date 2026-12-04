import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.Topology.Separation.Basic

/-! A constructible incidence set in complex affine parameter space admits
a nonempty Zariski open of avoidance when its complex points miss a
nonempty Euclidean open. -/

namespace Mumford.ConstructibleAnalyticAvoidance

open Filter Set Topology MvPolynomial PrimeSpectrum

noncomputable section

variable {ι : Type*}
local notation "A" => MvPolynomial ι ℂ

/-- The closed point of the affine spectrum corresponding to a tuple. -/
def affinePoint (x : ι → ℂ) : PrimeSpectrum A :=
  ⟨RingHom.ker (eval x), RingHom.ker_isPrime _⟩

theorem affinePoint_mem_basicOpen (x : ι → ℂ) (f : A) :
    affinePoint x ∈ basicOpen f ↔ eval x f ≠ 0 := by
  rw [mem_basicOpen]
  exact not_congr (RingHom.mem_ker (f := eval x))

/-- A nonzero polynomial is nonzero somewhere in each nonempty
Euclidean open of affine space. -/
theorem exists_nonzero_evaluation_in_open [Finite ι] (f : A) (hf : f ≠ 0)
    {U : Set (ι → ℂ)} (hU : IsOpen U) (hU₀ : U.Nonempty) :
    ∃ x ∈ U, eval x f ≠ 0 := by
  by_contra h
  obtain ⟨x,hx⟩ := hU₀
  obtain ⟨s,hs,hsub⟩ := (isOpen_pi_iff'.mp hU) x hx
  apply hf
  refine MvPolynomial.funext_set s
    (fun i => infinite_of_mem_nhds (x i) ((hs i).1.mem_nhds (hs i).2)) ?_
  intro y hy
  rw [map_zero]
  by_contra he
  exact h ⟨y,hsub hy,he⟩

private theorem contains_basicOpen_of_bot_mem {C : Set (PrimeSpectrum A)}
    (hC : IsConstructible C) (hg : (⊥ : PrimeSpectrum A) ∈ C) :
    ∃ f : A, f ≠ 0 ∧ (basicOpen f : Set (PrimeSpectrum A)) ⊆ C := by
  obtain ⟨S,rfl⟩ := exists_constructibleSetData_iff.mpr hC
  obtain ⟨s,hs,hsg⟩ := mem_iUnion₂.mp hg
  have hg₀ : ∀ i, s.g i = 0 := by
    intro i
    have hi := (mem_zeroLocus _ _).mp hsg.1 (mem_range_self i)
    simpa using hi
  have hf : s.f ≠ 0 := by
    intro hf
    apply hsg.2
    rw [hf, mem_zeroLocus, singleton_subset_iff]
    exact Submodule.zero_mem _
  refine ⟨s.f,hf,fun p hp => mem_iUnion₂.mpr ⟨s,hs,?_⟩⟩
  change p ∈ zeroLocus (range s.g) \ zeroLocus {s.f}
  refine ⟨(mem_zeroLocus _ _).mpr ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩
    rw [hg₀]
    exact Submodule.zero_mem _
  · rwa [← mem_compl_iff, ← basicOpen_eq_zeroLocus_compl]

/-- A constructible set avoided by a nonempty Euclidean open of complex
points is avoided by a nonempty principal Zariski open. -/
theorem exists_basicOpen_avoiding [Finite ι] {C : Set (PrimeSpectrum A)}
    (hC : IsConstructible C) {U : Set (ι → ℂ)} (hU : IsOpen U) (hU₀ : U.Nonempty)
    (havoid : ∀ x ∈ U, affinePoint x ∉ C) :
    ∃ f : A, f ≠ 0 ∧ Disjoint (basicOpen f : Set (PrimeSpectrum A)) C := by
  have hg : (⊥ : PrimeSpectrum A) ∉ C := by
    intro h
    obtain ⟨f,hf,hsub⟩ := contains_basicOpen_of_bot_mem hC h
    obtain ⟨x,hx,he⟩ := exists_nonzero_evaluation_in_open f hf hU hU₀
    exact havoid x hx (hsub ((affinePoint_mem_basicOpen x f).mpr he))
  obtain ⟨f,hf,hsub⟩ := contains_basicOpen_of_bot_mem hC.compl hg
  exact ⟨f,hf,Set.disjoint_left.mpr (fun _ hp => hsub hp)⟩

/-- Specialization to the image of a constructible incidence under a
finitely presented affine morphism. -/
theorem exists_basicOpen_avoiding_incidence [Finite ι] {B : Type*} [CommRing B]
    (φ : A →+* B) (hφ : φ.FinitePresentation) {C : Set (PrimeSpectrum B)}
    (hC : IsConstructible C) {U : Set (ι → ℂ)} (hU : IsOpen U) (hU₀ : U.Nonempty)
    (havoid : ∀ x ∈ U, affinePoint x ∉ PrimeSpectrum.comap φ '' C) :
    ∃ f : A, f ≠ 0 ∧ Disjoint (basicOpen f : Set (PrimeSpectrum A)) (PrimeSpectrum.comap φ '' C) :=
  exists_basicOpen_avoiding (isConstructible_comap_image hφ hC) hU hU₀ havoid

#print axioms exists_basicOpen_avoiding
#print axioms exists_basicOpen_avoiding_incidence

end

end Mumford.ConstructibleAnalyticAvoidance
