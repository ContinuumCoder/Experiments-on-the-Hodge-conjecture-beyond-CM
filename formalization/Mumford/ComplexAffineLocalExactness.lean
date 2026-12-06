import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.LocalProperties.Exactness

/-! Testing exactness of numerator modules at the complex points of
a finite-type affine chart. -/

namespace Mumford.ComplexAffineLocalExactness

noncomputable section

variable {A : Type*} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]

theorem exists_evaluation_at_maximal (I : Ideal A) [I.IsMaximal] :
    ∃ x : A →ₐ[ℂ] ℂ, RingHom.ker x.toRingHom = I := by
  let : Field (A ⧸ I) := Ideal.Quotient.field I
  let : Module.Finite ℂ (A ⧸ I) := finite_of_finite_type_of_isJacobsonRing ℂ (A ⧸ I)
  let φ : (A ⧸ I) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  refine ⟨φ.comp (Ideal.Quotient.mkₐ ℂ I),?_⟩
  ext a
  change φ (Ideal.Quotient.mk I a) = 0 ↔ a ∈ I
  rw [map_eq_zero_iff φ φ.injective,Ideal.Quotient.eq_zero_iff_mem]

def complementAtEvaluation (x : A →ₐ[ℂ] ℂ) : Submonoid A := by
  let : (RingHom.ker x.toRingHom).IsPrime := RingHom.ker_isPrime x.toRingHom
  exact (RingHom.ker x.toRingHom).primeCompl

variable {M N L : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
  [Module A M] [Module A N] [Module A L]

/-- Complex-point localizations detect a short exact sequence on
an affine chart of finite type over the complex numbers. -/
theorem shortExact_of_atEvaluations (i : M →ₗ[A] N) (r : N →ₗ[A] L)
    (h : ∀ x : A →ₐ[ℂ] ℂ, let S := complementAtEvaluation x
      Function.Injective (LocalizedModule.map S i) ∧
      Function.Exact (LocalizedModule.map S i) (LocalizedModule.map S r) ∧
      Function.Surjective (LocalizedModule.map S r)) :
    Function.Injective i ∧ Function.Exact i r ∧ Function.Surjective r := by
  have hI (I : Ideal A) [I.IsMaximal] :
      Function.Injective (LocalizedModule.map I.primeCompl i) ∧
      Function.Exact (LocalizedModule.map I.primeCompl i) (LocalizedModule.map I.primeCompl r) ∧
      Function.Surjective (LocalizedModule.map I.primeCompl r) := by
    obtain ⟨x,hx⟩ := exists_evaluation_at_maximal I
    subst I
    let C (S : Submonoid A) : Prop := Function.Injective (LocalizedModule.map S i) ∧
      Function.Exact (LocalizedModule.map S i) (LocalizedModule.map S r) ∧
      Function.Surjective (LocalizedModule.map S r)
    have he : complementAtEvaluation x = (RingHom.ker x.toRingHom).primeCompl := by
      ext y
      rfl
    exact Eq.mp (congrArg C he) (h x)
  exact ⟨injective_of_localized_maximal i (fun I _ => (hI I).1),
    exact_of_localized_maximal i r (fun I _ => (hI I).2.1),
    surjective_of_localized_maximal r (fun I _ => (hI I).2.2)⟩

#print axioms shortExact_of_atEvaluations

end
end Mumford.ComplexAffineLocalExactness
