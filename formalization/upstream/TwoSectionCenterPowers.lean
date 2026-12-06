import MumfordUpstream.CubicRelativeCenterSpecialization
import Mathlib.Algebra.Module.Projective

/-! Disjoint finite-order sections remain disjoint and specialize as one union ideal. -/

namespace Mumford.Cubic.Toric

open MvPolynomial Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicWitnessFiniteAffineAmbient

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

variable {R : Type} [CommRing R]
private abbrev P := RelativeNewtonCoordinates R

private theorem evaluationKernels_coprime (p q : Fin 5 → R) (x : P (R := R))
    (hx : eval q x = 0) (hu : IsUnit (eval p x)) :
    IsCoprime (RingHom.ker (eval p)) (RingHom.ker (eval q)) := by
  let A := RingHom.ker (eval p)
  let B := RingHom.ker (eval q)
  let u := eval p x
  have h₀ : x - C u ∈ A := by
    change eval p (x - C u) = 0
    rw [(eval p).map_sub,eval_C]
    exact sub_self _
  have h₁ : x ∈ B := RingHom.mem_ker.mpr hx
  have h₂ : C u ∈ A ⊔ B := by
    have hR : B ≤ A ⊔ B := le_sup_right
    have hL : A ≤ A ⊔ B := le_sup_left
    have h : x - (x - C u) ∈ A ⊔ B := Ideal.sub_mem _ (hR h₁) (hL h₀)
    rwa [sub_sub_cancel] at h
  exact Ideal.isCoprime_iff_sup_eq.mpr
    (Ideal.eq_top_of_isUnit_mem (A ⊔ B) h₂ (hu.map (C : R →+* P (R := R))))

/-- The two corrected centers are comaximal when one polynomial
separates their two sections by a unit. -/
theorem relativeFramedCenters_coprime [Nontrivial R]
    (e : Fin 2 → P (R := R) ≃ₐ[R] P (R := R)) (p : Fin 2 → Fin 5 → R)
    (he : ∀ j, (eval 0).comp (e j).toRingHom = eval (p j))
    (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2)
    (x : P (R := R)) (hOther : eval (p 1) x = 0) (hOwn : IsUnit (eval (p 0) x)) :
    IsCoprime (relativeFramedCenter (e 0) (D 0)) (relativeFramedCenter (e 1) (D 1)) := by
  have h := (evaluationKernels_coprime (p 0) (p 1) x hOther hOwn).pow (m := 90) (n := 90)
  apply Ideal.isCoprime_iff_sup_eq.mpr
  apply top_unique
  have h₀ := (relativeFramedCenter_bounds (e 0) (p 0) (he 0) (D 0) (hD 0)).1
  have h₁ := (relativeFramedCenter_bounds (e 1) (p 1) (he 1) (D 1) (hD 1)).1
  exact h.sup_eq ▸ sup_le_sup h₀ h₁

/-- Extending the scheme-theoretic union of disjoint centers gives their
scheme-theoretic union in the fibre. -/
theorem coprimeCenter_union_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (I J : Ideal A) (h : IsCoprime I J) : (I ⊓ J).map f = I.map f ⊓ J.map f := by
  have h' : IsCoprime (I.map f) (J.map f) := by
    apply Ideal.isCoprime_iff_sup_eq.mpr
    rw [← Ideal.map_sup,h.sup_eq,Ideal.map_top]
  rw [← Ideal.mul_eq_inf_of_isCoprime h,Ideal.map_mul,Ideal.mul_eq_inf_of_isCoprime h']

/-- Projectivity of the two quotient modules gives projectivity for each
power of their union ideal by the Chinese remainder decomposition. -/
theorem coprimeCenter_union_power_projective {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (I J : Ideal B) (h : IsCoprime I J) (n : ℕ)
    [Module.Projective A (B ⧸ I^n)] [Module.Projective A (B ⧸ J^n)] :
    Module.Projective A (B ⧸ (I ⊓ J)^n) := by
  have hPow : (I ⊓ J)^n = I^n ⊓ J^n := by
    rw [← Ideal.mul_eq_inf_of_isCoprime h,mul_pow,Ideal.mul_eq_inf_of_isCoprime (h.pow (m := n) (n := n))]
  rw [hPow]
  let E : (B ⧸ I^n ⊓ J^n) ≃+* (B ⧸ I^n) × (B ⧸ J^n) :=
    Ideal.quotientInfEquivQuotientProd _ _ (h.pow (m := n) (n := n))
  let e : (B ⧸ I^n ⊓ J^n) ≃ₐ[A] (B ⧸ I^n) × (B ⧸ J^n) :=
    { E with
      commutes' := fun x => by
        apply Prod.ext
        · change (E (Ideal.Quotient.mk _ (algebraMap A B x))).1 = Ideal.Quotient.mk _ (algebraMap A B x)
          rw [Ideal.quotientInfEquivQuotientProd_fst]
          rfl
        · change (E (Ideal.Quotient.mk _ (algebraMap A B x))).2 = Ideal.Quotient.mk _ (algebraMap A B x)
          rw [Ideal.quotientInfEquivQuotientProd_snd]
          rfl }
  exact Module.Projective.of_equiv e.symm.toLinearEquiv

#print axioms relativeFramedCenters_coprime
#print axioms coprimeCenter_union_map
#print axioms coprimeCenter_union_power_projective

end
end Mumford.Cubic.Toric
