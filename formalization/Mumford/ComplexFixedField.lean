import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The coefficient fixed field of the complex numbers -/

namespace Mumford.ComplexFixedField

open Set MvPolynomial

noncomputable section

private def asRatEquiv (e : ℂ ≃+* ℂ) : ℂ ≃ₐ[ℚ] ℂ where
  __ := e
  commutes' q := by simp

private def translateVariable {ι : Type*} (i : ι) : MvPolynomial ι ℚ ≃ₐ[ℚ] MvPolynomial ι ℚ := by
  classical
  let fp : ι → MvPolynomial ι ℚ := fun j => X j + if j = i then 1 else 0
  let fm : ι → MvPolynomial ι ℚ := fun j => X j - if j = i then 1 else 0
  refine AlgEquiv.ofAlgHom (aeval fp) (aeval fm) ?_ ?_
  · apply MvPolynomial.algHom_ext
    intro j
    by_cases h : j = i <;> simp [fp, fm, h]
  · apply MvPolynomial.algHom_ext
    intro j
    by_cases h : j = i <;> simp [fp, fm, h]

private theorem translateVariable_X {ι : Type*} (i : ι) :
    translateVariable i (X i) = X i + 1 := by
  classical
  change aeval (fun j => X j + if j = i then 1 else 0) (X i) = X i + 1
  simp

private theorem exists_move_transcendental (x : ℂ) (hx : Transcendental ℚ x) :
    ∃ e : ℂ ≃ₐ[ℚ] ℂ, e x ≠ x := by
  classical
  have hx' : AlgebraicIndepOn ℚ id ({x} : Set ℂ) := by
    change AlgebraicIndependent ℚ ((↑) : ({x} : Set ℂ) → ℂ)
    let i : ({x} : Set ℂ) := ⟨x, mem_singleton x⟩
    let : Subsingleton ({x} : Set ℂ) := ⟨fun a b => Subtype.ext
      ((Set.mem_singleton_iff.mp a.property).trans (Set.mem_singleton_iff.mp b.property).symm)⟩
    exact (algebraicIndependent_singleton_iff i).2 hx
  obtain ⟨t, ht, ht'⟩ := exists_isTranscendenceBasis_superset hx'
  let v : t → ℂ := Subtype.val
  let i : t := ⟨x, ht (mem_singleton x)⟩
  let A := Algebra.adjoin ℚ (range v)
  let e : MvPolynomial t ℚ ≃ₐ[ℚ] A := ht'.1.aevalEquiv
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis v ht'
  let eA : A ≃+* A := (e.symm.trans ((translateVariable i).trans e)).toRingEquiv
  let E := IsAlgClosure.equivOfEquiv ℂ ℂ eA
  have hx' : (algebraMap A ℂ) (e (X i)) = x := by
    change aeval v (X i) = x
    simp [v, i]
  have hmove : E x = x + 1 := by
    rw [← hx', IsAlgClosure.equivOfEquiv_algebraMap]
    change (algebraMap A ℂ) (e (translateVariable i (e.symm (e (X i))))) = _
    rw [AlgEquiv.symm_apply_apply, translateVariable_X]
    change aeval v (X i + 1) = (algebraMap A ℂ) (e (X i)) + 1
    rw [hx']
    simp [v, i]
  refine ⟨asRatEquiv E, fun h => ?_⟩
  change E x = x at h
  rw [hmove] at h
  exact one_ne_zero (add_left_cancel (h.trans (add_zero x).symm) : (1 : ℂ) = 0)

/-- Every rational automorphism of the relative algebraic closure in `ℂ`
extends to a rational automorphism of all complex coefficients. -/
theorem extends_algebraicClosure (s : (algebraicClosure ℚ ℂ) ≃ₐ[ℚ] (algebraicClosure ℚ ℂ)) :
    ∃ E : ℂ ≃ₐ[ℚ] ℂ, ∀ q : algebraicClosure ℚ ℂ, E (q : ℂ) = (s q : ℂ) := by
  let F := algebraicClosure ℚ ℂ
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis F ℂ
  let v : t → ℂ := Subtype.val
  let A := Algebra.adjoin F (range v)
  let e : MvPolynomial t F ≃ₐ[F] A := ht.1.aevalEquiv
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis v ht
  let eA : A ≃+* A := e.toRingEquiv.symm.trans ((MvPolynomial.mapEquiv t s.toRingEquiv).trans e.toRingEquiv)
  let E := IsAlgClosure.equivOfEquiv ℂ ℂ eA
  use asRatEquiv E
  intro q
  change E (q : ℂ) = (s q : ℂ)
  have hq : (algebraMap A ℂ) (e (C q)) = (q : ℂ) := by
    change aeval v (C q) = (q : ℂ)
    simp
  rw [← hq, IsAlgClosure.equivOfEquiv_algebraMap]
  change (algebraMap A ℂ) (e ((MvPolynomial.mapEquiv t s.toRingEquiv) (e.symm (e (C q))))) = _
  rw [AlgEquiv.symm_apply_apply]
  change aeval v (MvPolynomial.map s.toRingHom (C q)) = _
  simp

/-- The fixed elements under all abstract coefficient automorphisms of
`ℂ` over `ℚ` are exactly the rational numbers. No continuity is required. -/
theorem mem_ratRange_iff_fixed (x : ℂ) :
    x ∈ range (algebraMap ℚ ℂ) ↔ ∀ e : ℂ ≃ₐ[ℚ] ℂ, e x = x := by
  constructor
  · rintro ⟨r, rfl⟩ e
    exact e.commutes r
  · intro h
    by_cases hx : IsAlgebraic ℚ x
    · let q : algebraicClosure ℚ ℂ := ⟨x, mem_algebraicClosure_iff.mpr hx⟩
      have hq : ∀ s : (algebraicClosure ℚ ℂ) ≃ₐ[ℚ] (algebraicClosure ℚ ℂ), s q = q := by
        intro s
        obtain ⟨E, hE⟩ := extends_algebraicClosure s
        exact Subtype.ext ((hE q).symm.trans (h E))
      obtain ⟨r, hr⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed q).2 hq
      exact ⟨r, congrArg Subtype.val hr⟩
    · obtain ⟨e, he⟩ := exists_move_transcendental x hx
      exact (he (h e)).elim

#print axioms mem_ratRange_iff_fixed

end

end Mumford.ComplexFixedField
