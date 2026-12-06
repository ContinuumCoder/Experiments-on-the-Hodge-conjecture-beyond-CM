import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Polynomial.Inductions

/-! Injectivity on the base detects injectivity on an integral domain
extension and after inverting a base element. -/

namespace Mumford

open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem ringHom_injective_of_map_eq_zero {R A : Type*} [CommRing R] [CommRing A]
    (f : R →+* A) (h : ∀ x : R, f x = 0 → x = 0) : Function.Injective f := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply h
  rw [map_sub,hxy,sub_self]

theorem exists_polynomial_relation_constant_ne_zero {R A : Type*} [CommRing R] [Nontrivial R] [CommRing A]
    [IsDomain A] [Algebra R A] (x : A) (hx : x ≠ 0) (hI : IsIntegral R x) :
    ∃ q : R[X], q.coeff 0 ≠ 0 ∧ Polynomial.aeval x q = 0 := by
  classical
  let small (d : ℕ) := ∃ q : R[X], q ≠ 0 ∧ q.natDegree = d ∧ Polynomial.aeval x q = 0
  have h : ∃ d, small d := by
    obtain ⟨q,hMonic,hq⟩ := hI
    exact ⟨q.natDegree,q,hMonic.ne_zero,rfl,hq⟩
  obtain ⟨p,hp,hDeg,hEval⟩ := Nat.find_spec h
  refine ⟨p,fun hz => ?_,hEval⟩
  have hFactor : Polynomial.X * p.divX = p := by
    simpa only [hz,map_zero,add_zero] using Polynomial.X_mul_divX_add p
  have hn : p.divX ≠ 0 := by
    intro hZero
    rw [hZero,mul_zero] at hFactor
    exact hp hFactor.symm
  have hNew : Polynomial.aeval x p.divX = 0 := by
    let ev : R[X] →ₐ[R] A := Polynomial.aeval x
    have H : ev (Polynomial.X * p.divX) = 0 := hFactor.symm ▸ hEval
    rw [map_mul,show ev Polynomial.X = x from Polynomial.aeval_X _] at H
    exact (mul_eq_zero.mp H).resolve_left hx
  have hPos : 0 < p.natDegree := by
    by_contra! hh
    have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    exact hp (by rw [hpC,hz,map_zero])
  have hSmall : small p.divX.natDegree := ⟨p.divX,hn,rfl,hNew⟩
  have hMin := Nat.find_min' h hSmall
  rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one] at hMin
  omega

theorem injective_of_integral_algebraMap_comp {R A B : Type*} [CommRing R] [Nontrivial R] [CommRing A]
    [IsDomain A] [CommRing B] [Algebra R A] (f : A →+* B)
    (hI : ∀ x : A, IsIntegral R x) (hF : Function.Injective (f.comp (algebraMap R A))) :
    Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  by_contra hn
  obtain ⟨q,hq,hEval⟩ := exists_polynomial_relation_constant_ne_zero x hn (hI x)
  have h := congrArg f hEval
  change f (q.eval₂ (algebraMap R A) x) = f 0 at h
  rw [Polynomial.hom_eval₂,hx,Polynomial.eval₂_at_zero] at h
  apply hq
  apply hF
  change f (algebraMap R A (q.coeff 0)) = f (algebraMap R A 0)
  rw [map_zero (algebraMap R A)]
  exact h

theorem injective_of_away_algebraMap_comp {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] (r : R) [IsLocalization.Away r A] (f : A →+* B)
    (hF : Function.Injective (f.comp (algebraMap R A))) : Function.Injective f := by
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  obtain ⟨⟨a,d⟩,h⟩ := IsLocalization.surj (Submonoid.powers r) x
  have hF0 : (f.comp (algebraMap R A)) a = 0 := by
    change f (algebraMap R A a) = 0
    rw [← h,map_mul,hx,zero_mul]
  have ha := hF (hF0.trans (map_zero _).symm)
  rw [ha,map_zero] at h
  exact (IsLocalization.map_units A d).mul_right_cancel (h.trans (zero_mul _).symm)

#print axioms injective_of_integral_algebraMap_comp
#print axioms injective_of_away_algebraMap_comp

end
end Mumford
