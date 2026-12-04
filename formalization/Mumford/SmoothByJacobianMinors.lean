import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.RingHom.LocallyStandardSmooth

/-! The standard smooth charts of a complex affine system cut out by equations. -/

namespace Mumford.SmoothByJacobianMinors

open MvPolynomial Algebra

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

abbrev EquationAlgebra (f : κ → MvPolynomial ι ℂ) :=
  MvPolynomial ι ℂ ⧸ Ideal.span (Set.range f)

def jacobianMinor (f : κ → MvPolynomial ι ℂ) (c : κ ↪ ι) : MvPolynomial ι ℂ :=
  (Matrix.of fun i j => pderiv (c i) (f j)).det

private def minorClass (f : κ → MvPolynomial ι ℂ) (c : κ ↪ ι) : EquationAlgebra f :=
  Ideal.Quotient.mk _ (jacobianMinor f c)

private theorem presentation_jacobian (f : κ → MvPolynomial ι ℂ) (c : κ ↪ ι) :
    (PreSubmersivePresentation.naive (v := f) c c.injective).jacobian = minorClass f c := by
  rw [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
  change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
  congr 2
  ext i j : 1
  simp

variable [Finite ι]

private theorem awayMinor_standardSmooth (f : κ → MvPolynomial ι ℂ) (c : κ ↪ ι) :
    IsStandardSmooth ℂ (Localization.Away (minorClass f c)) := by
  let S := EquationAlgebra f
  let d := minorClass f c
  let T := Localization.Away d
  let P := PreSubmersivePresentation.naive (v := f) c c.injective
  let Q := PreSubmersivePresentation.localizationAway T d
  refine (show SubmersivePresentation ℂ T (Unit ⊕ ι) (Unit ⊕ κ) from
    { toPreSubmersivePresentation := Q.comp P
      jacobian_isUnit := ?_ }).isStandardSmooth
  rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian, Algebra.smul_def,
    show P.jacobian = d from presentation_jacobian f c,
    show Q.jacobian = algebraMap S T d from PreSubmersivePresentation.localizationAway_jacobian (S := T) d]
  exact (IsLocalization.Away.algebraMap_isUnit (S := T) d).mul
    (IsLocalization.Away.algebraMap_isUnit (S := T) d)

private theorem minorClasses_span_top (f : κ → MvPolynomial ι ℂ)
    (h : ∀ x : ι → ℂ, (∀ j, eval x (f j) = 0) → ∃ c : κ ↪ ι, eval x (jacobianMinor f c) ≠ 0) :
    Ideal.span (Set.range (minorClass f)) = ⊤ := by
  let I := Ideal.span (Set.range f ∪ Set.range (jacobianMinor f))
  have hz : zeroLocus ℂ I = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    rw [show I = _ from rfl, zeroLocus_span] at hx
    obtain ⟨c, hc⟩ := h x fun j => hx _ (Or.inl ⟨j, rfl⟩)
    exact hc (hx _ (Or.inr ⟨c, rfl⟩))
  have hrad : I.radical = ⊤ := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), hz, vanishingIdeal_empty]
  have hI : I = ⊤ := by
    apply (Ideal.eq_top_iff_one _).mpr
    have hm : 1 ∈ I.radical := by rw [hrad]; trivial
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hm
    simpa only [one_pow] using hn
  let q := Ideal.Quotient.mk (Ideal.span (Set.range f))
  have hf (j : κ) : q (f j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
  calc
    Ideal.span (Set.range (minorClass f)) = I.map q := by
      rw [show I = _ from rfl, Ideal.map_span, Set.image_union, Ideal.span_union,
        ← Set.range_comp', ← Set.range_comp']
      have hbot : Ideal.span (Set.range (fun j => q (f j))) = ⊥ := by
        apply le_antisymm (Ideal.span_le.mpr ?_) bot_le
        rintro _ ⟨j, rfl⟩
        change q (f j) ∈ (⊥ : Ideal (EquationAlgebra f))
        rw [hf]
        exact zero_mem _
      rw [hbot, bot_sup_eq]
      rfl
    _ = ⊤ := by rw [hI, Ideal.map_top]

/-- A complex affine system with a maximal-rank Jacobian at each complex point
is smooth. The proof uses the actual principal opens of the maximal minors. -/
theorem equationAlgebra_smooth (f : κ → MvPolynomial ι ℂ)
    (h : ∀ x : ι → ℂ, (∀ j, eval x (f j) = 0) → ∃ c : κ ↪ ι, eval x (jacobianMinor f c) ≠ 0) :
    Smooth ℂ (EquationAlgebra f) := by
  apply RingHom.smooth_algebraMap.mp
  apply RingHom.smooth_iff_locally_isStandardSmooth.mpr
  refine ⟨Set.range (minorClass f), minorClasses_span_top f h, ?_⟩
  rintro _ ⟨c, rfl⟩
  rw [← IsScalarTower.algebraMap_eq, RingHom.isStandardSmooth_algebraMap]
  exact awayMinor_standardSmooth f c

#print axioms equationAlgebra_smooth

end

end Mumford.SmoothByJacobianMinors
