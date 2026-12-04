import Mumford.ConstructibleAnalyticAvoidance
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Nullstellensatz

/-! Chevalley's theorem on complex points of an affine polynomial incidence. -/

namespace Mumford.ConstructibleAnalyticAvoidance

open Set Topology MvPolynomial PrimeSpectrum

noncomputable section

universe u v

variable {ι : Type u} {μ : Type v}
local notation "A" => MvPolynomial ι ℂ
local notation "B" => MvPolynomial (μ ⊕ ι) ℂ

/-- The map forgetting the auxiliary variables. -/
def parameterInclusion : A →+* B := (rename Sum.inr).toRingHom

theorem parameterInclusion_finitePresentation [Finite μ] :
    (parameterInclusion (ι := ι) (μ := μ)).FinitePresentation := by
  let e := sumRingEquiv ℂ μ ι
  have he : parameterInclusion (ι := ι) (μ := μ) =
      e.symm.toRingHom.comp (C : A →+* MvPolynomial μ A) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [parameterInclusion, e, sumRingEquiv_symm_C_C]
    · intro i
      simp [parameterInclusion, e, sumRingEquiv_symm_C_X]
  rw [he]
  exact (RingHom.FinitePresentation.of_bijective e.symm.bijective).comp
    (RingHom.finitePresentation_algebraMap.mpr (Algebra.FinitePresentation.mvPolynomial_of_finitePresentation μ))

/-- The constructible incidence imposes the equations in `g` and the
single nonvanishing condition `f`. Multiple nonvanishing conditions can
be encoded by their product. -/
def PolynomialIncidence {n : ℕ} (f : B) (g : Fin n → B) : BasicConstructibleSetData B :=
  ⟨f,n,g⟩

theorem isConstructible_projectedPolynomialIncidence [Finite μ]
    {n : ℕ} (f : B) (g : Fin n → B) :
    IsConstructible (PrimeSpectrum.comap parameterInclusion '' (PolynomialIncidence f g).toSet) := by
  apply isConstructible_comap_image parameterInclusion_finitePresentation
  let S : ConstructibleSetData B := {PolynomialIncidence f g}
  simpa [S, ConstructibleSetData.toSet] using S.isConstructible_toSet

/-- Complex points in the image of the prime-spectrum incidence admit
complex auxiliary coordinates satisfying the same equations and inequation. -/
theorem affinePoint_mem_projectedPolynomialIncidence_iff [Finite ι] [Finite μ]
    {n : ℕ} (f : B) (g : Fin n → B) (x : ι → ℂ) :
    affinePoint x ∈ PrimeSpectrum.comap parameterInclusion '' (PolynomialIncidence f g).toSet ↔
      ∃ y : μ → ℂ, (∀ j, eval (Sum.elim y x) (g j) = 0) ∧ eval (Sum.elim y x) f ≠ 0 := by
  constructor
  · rintro ⟨q,hq,hqx⟩
    have hF : f ∉ q.asIdeal := fun hf => hq.2 ((mem_zeroLocus _ _).mpr ((singleton_subset_iff).mpr hf))
    have hG (j : Fin n) : g j ∈ q.asIdeal := (mem_zeroLocus _ _).mp hq.1 (mem_range_self j)
    have : q.asIdeal.IsPrime := q.isPrime
    have h := (MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ℂ) q.asIdeal)
    rw [← h] at hF
    have hz : ∃ z : μ ⊕ ι → ℂ, z ∈ MvPolynomial.zeroLocus ℂ q.asIdeal ∧ aeval z f ≠ 0 := by
      by_contra hc
      apply hF
      intro z hz
      by_contra hf
      exact hc ⟨z,hz,hf⟩
    obtain ⟨z,hz,hfz⟩ := hz
    have hbase (i : ι) : z (.inr i) = x i := by
      have hI : parameterInclusion (μ := μ) (X i - C (x i)) ∈ q.asIdeal := by
        change X i - C (x i) ∈ (PrimeSpectrum.comap parameterInclusion q).asIdeal
        rw [hqx]
        change X i - C (x i) ∈ RingHom.ker (eval x)
        simp
      have hE := hz _ hI
      simpa [parameterInclusion, sub_eq_zero] using hE
    have hs : Sum.elim (z ∘ Sum.inl) x = z := by
      funext i
      cases i with
      | inl i => rfl
      | inr i => exact (hbase i).symm
    refine ⟨z ∘ Sum.inl, ?_⟩
    rw [hs]
    exact ⟨fun j => hz _ (hG j),hfz⟩
  · rintro ⟨y,hg,hf⟩
    let z := Sum.elim y x
    refine ⟨affinePoint z,⟨?_,?_⟩,?_⟩
    · apply (mem_zeroLocus _ _).mpr
      rintro _ ⟨j,rfl⟩
      exact (RingHom.mem_ker (f := eval z)).mpr (hg j)
    · intro hz
      exact hf ((RingHom.mem_ker (f := eval z)).mp
        ((mem_zeroLocus _ _).mp hz (mem_singleton f)))
    · apply PrimeSpectrum.ext
      ext p
      change parameterInclusion p ∈ RingHom.ker (eval z) ↔ p ∈ RingHom.ker (eval x)
      simp [parameterInclusion, eval_rename, z]

/-- A polynomial incidence with no solution over a nonempty open of
complex parameters has no solution over a nonempty principal Zariski open. -/
theorem exists_basicOpen_avoiding_polynomial_solution [Finite ι] [Finite μ]
    {n : ℕ} (f : B) (g : Fin n → B) {U : Set (ι → ℂ)} (hU : IsOpen U) (hU₀ : U.Nonempty)
    (havoid : ∀ x ∈ U,
      ¬ ∃ y : μ → ℂ, (∀ j, eval (Sum.elim y x) (g j) = 0) ∧ eval (Sum.elim y x) f ≠ 0) :
    ∃ d : A, d ≠ 0 ∧ ∀ x : ι → ℂ, eval x d ≠ 0 →
      ¬ ∃ y : μ → ℂ, (∀ j, eval (Sum.elim y x) (g j) = 0) ∧ eval (Sum.elim y x) f ≠ 0 := by
  obtain ⟨d,hd,hdisj⟩ := exists_basicOpen_avoiding (isConstructible_projectedPolynomialIncidence f g)
    hU hU₀ (fun x hx hm => havoid x hx ((affinePoint_mem_projectedPolynomialIncidence_iff f g x).mp hm))
  exact ⟨d,hd,fun x hx hm => Set.disjoint_left.mp hdisj
    ((affinePoint_mem_basicOpen x d).mpr hx) ((affinePoint_mem_projectedPolynomialIncidence_iff f g x).mpr hm)⟩

#print axioms affinePoint_mem_projectedPolynomialIncidence_iff
#print axioms exists_basicOpen_avoiding_polynomial_solution

end

end Mumford.ConstructibleAnalyticAvoidance
