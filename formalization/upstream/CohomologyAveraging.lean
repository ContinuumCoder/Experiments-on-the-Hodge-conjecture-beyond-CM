import MumfordUpstream.QuotientTrace
import MumfordUpstream.GeometricCorrespondences

/-! # Finite averaging on actual Betti cohomology

The projector is the average of pullbacks by the group morphisms. This
is the averaging operation for the quotient construction in §2.1.
The group action and its realization on the chosen cyclic covers are
separate geometric inputs.
-/

namespace Mumford.Betti

noncomputable section

open CategoryTheory
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.Betti.Scheme

variable {G : Type*} [Group G] [Fintype G] {X : Variety}

def cohomologyAverage (a : G → (X.toOver ⟶ X.toOver)) (n : ℕ) :
    Module.End ℚ (X.rationalCohomology n) :=
  (Fintype.card G : ℚ)⁻¹ • ∑ g, pullback (a g) n

theorem cohomologyAverage_fixed (a : G → (X.toOver ⟶ X.toOver))
    (hmul : ∀ g h, a (g * h) = a g ≫ a h) (n : ℕ) (x : X.rationalCohomology n) (g : G) :
    pullback (a g) n (cohomologyAverage a n x) = cohomologyAverage a n x := by
  have he (h : G) : pullback (a g) n (pullback (a h) n x) = pullback (a (g * h)) n x := by
    have hc := schemeBettiMap_comp (a g) (a h) n
    rw [← hmul] at hc
    exact (ConcreteCategory.congr_hom hc x).symm
  simp only [cohomologyAverage, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, he]
  exact congrArg (fun v => (Fintype.card G : ℚ)⁻¹ • v)
    (Equiv.sum_comp (Equiv.mulLeft g) (fun h => pullback (a h) n x))

theorem cohomologyAverage_eq_of_fixed (a : G → (X.toOver ⟶ X.toOver)) (n : ℕ)
    (x : X.rationalCohomology n) (hx : ∀ g, pullback (a g) n x = x) :
    cohomologyAverage a n x = x := by
  have hn : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [cohomologyAverage, LinearMap.smul_apply, LinearMap.sum_apply, hx, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hn]

theorem cohomologyAverage_idempotent (a : G → (X.toOver ⟶ X.toOver))
    (hmul : ∀ g h, a (g * h) = a g ≫ a h) (n : ℕ) :
    (cohomologyAverage a n).comp (cohomologyAverage a n) = cohomologyAverage a n := by
  ext x
  exact cohomologyAverage_eq_of_fixed a n _ (cohomologyAverage_fixed a hmul n x)

omit [Group G] in
theorem cohomologyAverage_preserves_algebraic (a : G → (X.toOver ⟶ X.toOver)) (p : ℕ)
    (x : X.rationalCohomology (p + p)) (hx : x ∈ X.geometricAlgebraicClasses p) :
    cohomologyAverage a (p + p) x ∈ X.geometricAlgebraicClasses p := by
  simp only [cohomologyAverage, LinearMap.smul_apply, LinearMap.sum_apply]
  apply (X.geometricAlgebraicClasses p).smul_mem
  exact (X.geometricAlgebraicClasses p).sum_mem fun g _ =>
    Mumford.GeometricCorrespondences.evenPullback_preserves_algebraic (a g) p x hx

end

#print axioms cohomologyAverage_idempotent
#print axioms cohomologyAverage_preserves_algebraic

end Mumford.Betti
