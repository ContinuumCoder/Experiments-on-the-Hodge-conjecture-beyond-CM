import OAI.AlgebraicGeometry.HilbertScheme.Presentations.Hilbert.Polynomial
import OAI.NumberTheory.PiExponent.LocalAlgebra.PrimeHilbertComparison
import OAI.NumberTheory.PiExponent.Polynomials.HilbertPolynomial

/-! The degree quotients of the native Hilbert functor agree with the
graded sections used in the Hilbert polynomial degree theorem. -/

namespace MumfordUpstream.CurveProjectiveHilbertFamilies

open OAI.AlgebraicGeometry.HilbertScheme.Presentations.Hilbert.Polynomial.GradedHilbert
open OAI.PiExponentJets.W64

noncomputable section

variable {K : Type} [Field K] {n : ℕ}

theorem hilbertFunction_eq_finrank_quotientSection (I : Ideal (CoordinateRing K n)) (d : ℕ) :
    hilbertFunction I d = Module.finrank K (quotientSection I d) := by
  let f := (Ideal.Quotient.mkₐ K I).toLinearMap.comp (grading K n d).subtype
  have hKer : LinearMap.ker f = degreeRelations I d := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  have hRange : LinearMap.range f = quotientSection I d := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
    rfl
  change Module.finrank K ((grading K n d) ⧸ degreeRelations I d) = _
  rw [← hKer, ← hRange]
  exact LinearEquiv.finrank_eq f.quotKerEquivRange

theorem hilbertPolynomial_prime_natDegree_add_one_eq_krullDim
    (I : HomogeneousIdeal (grading K n)) [I.toIdeal.IsPrime]
    (i : Fin (n + 1)) (hi : MvPolynomial.X i ∉ I.toIdeal)
    (P : Polynomial ℚ) (hP : HasHilbertPolynomial I.toIdeal P) :
    (P.natDegree + 1 : WithBot ℕ∞) = ringKrullDim (CoordinateRing K n ⧸ I.toIdeal) := by
  obtain ⟨N, hN⟩ := hP
  exact OAI.PiExponentJets.W24.prime_hilbert_natDegree_add_one_eq_krullDim
    I.toIdeal I.isHomogeneous i hi P N (fun d hd => by
      rw [← hilbertFunction_eq_finrank_quotientSection]
      exact (hN d hd).symm)

theorem hilbertPolynomial_natDegree_antitone_of_homogeneous
    {I J : HomogeneousIdeal (grading K n)} (hIJ : I.toIdeal ≤ J.toIdeal)
    {P Q : Polynomial ℚ} (hP : HasHilbertPolynomial I.toIdeal P)
    (hQ : HasHilbertPolynomial J.toIdeal Q) : Q.natDegree ≤ P.natDegree := by
  obtain ⟨NP, hNP⟩ := hP
  obtain ⟨NQ, hNQ⟩ := hQ
  have hI := OAI.PiExponentJets.W22.actualHP_unique I.toIdeal I.isHomogeneous P NP
    (fun d hd => by rw [← hilbertFunction_eq_finrank_quotientSection]; exact hNP d hd.le)
  have hJ := OAI.PiExponentJets.W22.actualHP_unique J.toIdeal J.isHomogeneous Q NQ
    (fun d hd => by rw [← hilbertFunction_eq_finrank_quotientSection]; exact hNQ d hd.le)
  rw [← hI, ← hJ]
  exact OAI.PiExponentJets.W22.actualHP_natDegree_antitone I.isHomogeneous J.isHomogeneous hIJ

#print axioms hilbertPolynomial_prime_natDegree_add_one_eq_krullDim
#print axioms hilbertPolynomial_natDegree_antitone_of_homogeneous

end
end MumfordUpstream.CurveProjectiveHilbertFamilies
