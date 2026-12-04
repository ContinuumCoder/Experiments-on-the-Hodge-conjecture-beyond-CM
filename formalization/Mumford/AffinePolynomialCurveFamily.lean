import Mumford.DoubleSolidScheme
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! A family of polynomial curves on an affine hypersurface, obtained
by imposing the coefficients of the substituted equation. -/

namespace Mumford.DoubleSolid

open MvPolynomial
open scoped Polynomial

noncomputable section

variable {ι κ : Type}

private def substitutedFamilyEquation (F : MvPolynomial ι ℂ)
    (u : ι → (MvPolynomial κ ℂ)[X]) : (MvPolynomial κ ℂ)[X] :=
  eval₂Hom (Polynomial.C.comp C) u F

private def polynomialCurveFamilyIdeal (F : MvPolynomial ι ℂ)
    (u : ι → (MvPolynomial κ ℂ)[X]) : Ideal (MvPolynomial κ ℂ) :=
  Ideal.span (Set.range (substitutedFamilyEquation F u).coeff)

abbrev PolynomialCurveFamilyRing (F : MvPolynomial ι ℂ) (u : ι → (MvPolynomial κ ℂ)[X]) :=
  MvPolynomial κ ℂ ⧸ polynomialCurveFamilyIdeal F u

/-- The polynomial family takes values in the original hypersurface. -/
def polynomialCurveFamilyEvaluation (F : MvPolynomial ι ℂ) (u : ι → (MvPolynomial κ ℂ)[X]) :
    HypersurfaceAlgebra F →+* (PolynomialCurveFamilyRing F u)[X] := by
  let q := Ideal.Quotient.mk (polynomialCurveFamilyIdeal F u)
  let E := (Polynomial.mapRingHom q).comp (eval₂Hom (Polynomial.C.comp C) u)
  have h : Ideal.span (Set.range fun _ : Unit => F) ≤ RingHom.ker E := by
    apply Ideal.span_le.mpr
    rintro _ ⟨_,rfl⟩
    change (substitutedFamilyEquation F u).map q = 0
    ext j
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j))
  exact Ideal.Quotient.lift _ E h

private theorem polynomialCurveFamilyEvaluation_X (F : MvPolynomial ι ℂ)
    (u : ι → (MvPolynomial κ ℂ)[X]) (i : ι) :
    polynomialCurveFamilyEvaluation F u (Ideal.Quotient.mk _ (X i)) =
      (u i).map (Ideal.Quotient.mk (polynomialCurveFamilyIdeal F u)) := by
  change Polynomial.mapRingHom _ (eval₂Hom (Polynomial.C.comp C) u (X i)) = _
  rw [eval₂Hom_X']
  rfl

private theorem polynomialCurveFamilyEvaluation_C (F : MvPolynomial ι ℂ)
    (u : ι → (MvPolynomial κ ℂ)[X]) (c : ℂ) :
    polynomialCurveFamilyEvaluation F u (Ideal.Quotient.mk _ (C c)) =
      Polynomial.C (Ideal.Quotient.mk (polynomialCurveFamilyIdeal F u) (C c)) := by
  change Polynomial.mapRingHom _ (eval₂Hom (Polynomial.C.comp C) u (C c)) = _
  rw [eval₂Hom_C, RingHom.comp_apply]
  exact Polynomial.map_C _

/-- At a parameter for which the specialized curve satisfies the
equation, its value at zero equals the specified point of the hypersurface. -/
theorem polynomialCurveFamilySpecialization (F : MvPolynomial ι ℂ)
    (u : ι → (MvPolynomial κ ℂ)[X]) (t : κ → ℂ)
    (y : ι → ℂ) (hF : eval₂Hom Polynomial.C (fun i => (u i).map (eval t)) F = 0)
    (hy : ∀ i, ((u i).map (eval t)).eval 0 = y i) :
    ∃ χ : PolynomialCurveFamilyRing F u →+* ℂ,
      ((Polynomial.eval₂RingHom χ 0).comp (polynomialCurveFamilyEvaluation F u)).comp
        (Ideal.Quotient.mk _) = eval y := by
  have h : (substitutedFamilyEquation F u).map (eval t) = 0 := by
    let φ := (Polynomial.mapRingHom (eval t)).comp (eval₂Hom (Polynomial.C.comp C) u)
    have hφ : φ = eval₂Hom Polynomial.C (fun i => (u i).map (eval t)) := by
      apply MvPolynomial.ringHom_ext <;> intro a <;> simp [φ]
    exact (DFunLike.congr_fun hφ F).trans hF
  have hker : polynomialCurveFamilyIdeal F u ≤ RingHom.ker (eval t) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change eval t ((substitutedFamilyEquation F u).coeff j) = 0
    rw [← Polynomial.coeff_map, h, Polynomial.coeff_zero]
  let χ := Ideal.Quotient.lift (polynomialCurveFamilyIdeal F u) (eval t) hker
  refine ⟨χ,?_⟩
  apply MvPolynomial.ringHom_ext
  · intro c
    change (polynomialCurveFamilyEvaluation F u (Ideal.Quotient.mk _ (C c))).eval₂ χ 0 = _
    rw [polynomialCurveFamilyEvaluation_C, Polynomial.eval₂_C]
    change eval t (C c) = eval y (C c)
    rw [eval_C,eval_C]
  · intro i
    change (polynomialCurveFamilyEvaluation F u (Ideal.Quotient.mk _ (X i))).eval₂ χ 0 = _
    rw [polynomialCurveFamilyEvaluation_X, Polynomial.eval₂_map,
      show χ.comp (Ideal.Quotient.mk (polynomialCurveFamilyIdeal F u)) = eval t from rfl]
    rw [eval_X]
    simpa only [Polynomial.eval_map] using hy i

/-- If the evaluations cover all ordinary points of a nonempty
principal open of an integral hypersurface, the family is dominant. -/
theorem polynomialCurveFamilyEvaluation_injective (F w : MvPolynomial ι ℂ) [Finite ι]
    (u : ι → (MvPolynomial κ ℂ)[X]) [IsDomain (HypersurfaceAlgebra F)]
    (hw : Ideal.Quotient.mk _ w ≠ (0 : HypersurfaceAlgebra F))
    (h : ∀ y : ι → ℂ, eval y F = 0 → eval y w ≠ 0 →
      ∃ χ : PolynomialCurveFamilyRing F u →+* ℂ,
        ((Polynomial.eval₂RingHom χ 0).comp (polynomialCurveFamilyEvaluation F u)).comp
          (Ideal.Quotient.mk _) = eval y) :
    Function.Injective (polynomialCurveFamilyEvaluation F u) := by
  let I : Ideal (MvPolynomial ι ℂ) := Ideal.span (Set.range fun _ : Unit => F)
  let q := Ideal.Quotient.mk I
  apply (injective_iff_map_eq_zero (f := polynomialCurveFamilyEvaluation F u)).mpr
  intro b hb
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective b
  have hzero : w * f ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    intro y hy
    have hyF : eval y F = 0 := hy F (Ideal.subset_span ⟨(),rfl⟩)
    change eval y (w * f) = 0
    rw [map_mul]
    by_cases hyw : eval y w = 0
    · rw [hyw,zero_mul]
    obtain ⟨χ,hχ⟩ := h y hyF hyw
    have hf : eval y f = 0 := by
      rw [← hχ]
      change (polynomialCurveFamilyEvaluation F u (q f)).eval₂ χ 0 = 0
      rw [show polynomialCurveFamilyEvaluation F u (q f) = 0 from hb, Polynomial.eval₂_zero]
    rw [hf,mul_zero]
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp hzero
  have hq : q (w * f) ^ n = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hn
  have hm : q (w * f) = 0 := isNilpotent_iff_eq_zero.mp ⟨n,hq⟩
  rw [map_mul] at hm
  exact (mul_eq_zero.mp hm).resolve_left hw

#print axioms polynomialCurveFamilySpecialization
#print axioms polynomialCurveFamilyEvaluation_injective

end
end Mumford.DoubleSolid
