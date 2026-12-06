import Mathlib.RingTheory.LocalProperties.Exactness
import Mathlib.RingTheory.Nullstellensatz

/-! Exactness of modules on a polynomial Newton chart can be checked
at its evaluation points over an algebraically closed field. -/

namespace Mumford.Cubic.Toric

open MvPolynomial

noncomputable section
set_option maxHeartbeats 800000

variable {K σ : Type*} [Field K] [IsAlgClosed K] [Finite σ]

local instance evaluationIdeal_isPrime (y : σ → K) : (RingHom.ker (eval y)).IsPrime :=
  RingHom.ker_isPrime (eval y)

theorem maximalIdeal_eq_ker_eval {I : Ideal (MvPolynomial σ K)} (hI : I.IsMaximal) :
    ∃ y : σ → K, I = RingHom.ker (eval y) := by
  obtain ⟨y,rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hI
  refine ⟨y,?_⟩
  ext p
  rw [mem_vanishingIdeal_singleton_iff,RingHom.mem_ker,aeval_eq_eval]

variable {M N L : Type*} [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid L]
  [Module (MvPolynomial σ K) M] [Module (MvPolynomial σ K) N] [Module (MvPolynomial σ K) L]

theorem exact_of_evaluationStalks (f : M →ₗ[MvPolynomial σ K] N)
    (g : N →ₗ[MvPolynomial σ K] L)
    (h : ∀ y : σ → K,
      Function.Injective (LocalizedModule.map (RingHom.ker (eval y)).primeCompl f) ∧
      Function.Exact (LocalizedModule.map (RingHom.ker (eval y)).primeCompl f)
        (LocalizedModule.map (RingHom.ker (eval y)).primeCompl g) ∧
      Function.Surjective (LocalizedModule.map (RingHom.ker (eval y)).primeCompl g)) :
    Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g := by
  refine ⟨injective_of_localized_maximal f ?_,
    exact_of_localized_maximal f g ?_,surjective_of_localized_maximal g ?_⟩
  · intro J hJ
    obtain ⟨y,rfl⟩ := maximalIdeal_eq_ker_eval hJ
    exact (h y).1
  · intro J hJ
    obtain ⟨y,rfl⟩ := maximalIdeal_eq_ker_eval hJ
    exact (h y).2.1
  · intro J hJ
    obtain ⟨y,rfl⟩ := maximalIdeal_eq_ker_eval hJ
    exact (h y).2.2

#print axioms exact_of_evaluationStalks

end
end Mumford.Cubic.Toric
