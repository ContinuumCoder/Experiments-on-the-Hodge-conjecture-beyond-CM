import Mumford.LocalizedQuadraticCover
import Mumford.BranchConicDiscriminant

/-! Over an algebraically closed field the affine model of a
nondegenerate quadratic double cover of the line is either the
affine line or the principal open where its parameter is invertible. -/

namespace Mumford.DoubleSolid

open Mumford.QuadraticCover
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {K : Type*} [Field K] [CharZero K]

private abbrev A := Polynomial K
private abbrev Q (a b c : K) : K[X] :=
  Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c

private theorem rootRingHom_ext {q : K[X]} {S : Type*} [CommRing S] [Algebra K S]
    {f g : RootAlgebra q →ₐ[K] S}
    (hX : f (algebraMap (A (K := K)) (RootAlgebra q) Polynomial.X) =
      g (algebraMap (A (K := K)) (RootAlgebra q) Polynomial.X))
    (hW : f (rootCoordinate q) = g (rootCoordinate q)) : f = g := by
  apply AlgHom.coe_ringHom_injective
  apply AdjoinRoot.ringHom_ext
  · have h : f.comp (Algebra.algHom K (A (K := K)) (RootAlgebra q)) =
        g.comp (Algebra.algHom K (A (K := K)) (RootAlgebra q)) :=
      Polynomial.algHom_ext hX
    exact congrArg AlgHom.toRingHom h
  · exact hW

theorem polynomial_eq_quadratic_of_natDegree_le {q : K[X]} (h : q.natDegree ≤ 2) :
    q = Q (q.coeff 2) (q.coeff 1) (q.coeff 0) := by
  apply Polynomial.ext
  intro n
  by_cases hn : n ≤ 2
  · interval_cases n <;> simp [Q, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_C]
  · have hd : q.natDegree < n := lt_of_le_of_lt h (Nat.lt_of_not_ge hn)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd]
    have h₀ : n ≠ 0 := by omega
    have h₁ : n ≠ 1 := by omega
    have h₂ : n ≠ 2 := by omega
    simp [Q, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_C, h₀, h₁, h₂, Ne.symm h₀, Ne.symm h₁, Ne.symm h₂]

private def conicRingLift {q : K[X]} {S : Type*} [CommRing S] [Algebra K S]
    (x w : S) (h : w ^ 2 = Polynomial.aeval x q) : RootAlgebra q →ₐ[K] S :=
  AdjoinRoot.liftAlgHom _ (Polynomial.aeval x) w (by
    simp only [rootEquation, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C, sub_eq_zero]
    exact h)

private theorem conicRingLift_base {q : K[X]} {S : Type*} [CommRing S] [Algebra K S]
    (x w : S) (h : w ^ 2 = Polynomial.aeval x q) (v : K[X]) :
    conicRingLift x w h (algebraMap K[X] (RootAlgebra q) v) = Polynomial.aeval x v :=
  AdjoinRoot.liftAlgHom_of _ _ _ _ _

private theorem conicRingLift_root {q : K[X]} {S : Type*} [CommRing S] [Algebra K S]
    (x w : S) (h : w ^ 2 = Polynomial.aeval x q) :
    conicRingLift x w h (rootCoordinate q) = w :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

private theorem algebraMap_quadratic {S : Type*} [CommRing S] [Algebra K S] (x : S) (a b c : K) :
    Polynomial.aeval x (Q a b c) =
      algebraMap K S a * x ^ 2 + algebraMap K S b * x + algebraMap K S c := by
  simp only [Q, map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]

/-- A double cover defined by a nonconstant linear polynomial is an
affine line. The root is the free coordinate. -/
def conicLinearRingEquiv (b c : K) (hb : b ≠ 0) :
    RootAlgebra (Q 0 b c) ≃ₐ[K] K[X] := by
  let q := Q 0 b c
  let R := RootAlgebra q
  let w := rootCoordinate q
  let x := algebraMap K[X] R Polynomial.X
  have hW : w ^ 2 = algebraMap K R b*x + algebraMap K R c := by
    let ψ : K[X] →ₐ[K] R := Algebra.algHom K K[X] R
    have hψ : ψ = Polynomial.aeval x := Polynomial.algHom_ext (Polynomial.aeval_X x).symm
    rw [rootCoordinate_sq]
    change ψ (Q 0 b c) = _
    rw [hψ, algebraMap_quadratic, map_zero, zero_mul, zero_add]
  let b' : K[X] := Polynomial.C b
  let c' : K[X] := Polynomial.C c
  let v := (Polynomial.X ^ 2 - c') * Polynomial.C b⁻¹
  have hv : Polynomial.X ^ 2 = Polynomial.aeval v q := by
    have hh : b' * Polynomial.C b⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hb, map_one]
    change Polynomial.X ^ 2 = Polynomial.aeval v (Q 0 b c)
    rw [algebraMap_quadratic, map_zero, zero_mul, zero_add]
    change Polynomial.X ^ 2 = b' * ((Polynomial.X ^ 2 - c') * Polynomial.C b⁻¹) + c'
    rw [mul_left_comm, hh, mul_one, sub_add_cancel]
  let f := conicRingLift v Polynomial.X hv
  let g : K[X] →ₐ[K] R := Polynomial.aeval w
  have fW : f w = Polynomial.X := conicRingLift_root v _ hv
  have gX : g Polynomial.X = w := Polynomial.aeval_X _
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply Polynomial.algHom_ext
    change f (g Polynomial.X) = Polynomial.X
    rw [gX, fW]
  · apply rootRingHom_ext
    · change g (f x) = x
      have fX : f x = v := (conicRingLift_base v _ hv _).trans (Polynomial.aeval_X _)
      have gC (z : K) : g (Polynomial.C z) = algebraMap K R z := g.commutes z
      simp only [fX, v, map_mul g, map_sub g, map_pow g, gX, c', gC, hW, add_sub_cancel_right]
      rw [mul_right_comm, ← map_mul, mul_inv_cancel₀ hb, map_one, one_mul]
    · change g (f w) = w
      rw [fW, gX]

/-- Completing the square on a nonsingular quadratic cover identifies
its affine double-cover chart with the multiplicative group. -/
def conicQuadraticRingEquiv (e β c : K) (he : e ≠ 0) (hk : c - β^2 ≠ 0) :
    RootAlgebra (Q (e^2) (2*e*β) c) ≃ₐ[K] Localization.Away (Polynomial.X : K[X]) := by
  let q := Q (e^2) (2*e*β) c
  let R := RootAlgebra q
  let S := Localization.Away (Polynomial.X : K[X])
  let k := c-β^2
  let x := algebraMap K[X] R Polynomial.X
  let w := rootCoordinate q
  let r := algebraMap K R
  let s := algebraMap K S
  let d := 2*e
  have hd : d ≠ 0 := mul_ne_zero (by norm_num) he
  let y := r e*x + r β
  have hR : w^2-y^2 = r k := by
    have hW : w^2 = r (e^2)*x^2 + r (2*e*β)*x + r c := by
      rw [rootCoordinate_sq]
      change (Algebra.algHom K K[X] R) q = _
      have E : Algebra.algHom K K[X] R = Polynomial.aeval x := Polynomial.algHom_ext
        (Polynomial.aeval_X x).symm
      simpa only [E, q] using algebraMap_quadratic x (e^2) (2*e*β) c
    simp only [y, k, hW, map_mul r, map_pow r, map_ofNat r, map_sub r]
    ring
  let v := w+y
  let W : Rˣ :=
    ⟨v, r k⁻¹*(w-y), by
      have h := congrArg (fun z : R => r k⁻¹*z) hR
      rw [← map_mul, inv_mul_cancel₀ hk, map_one] at h
      dsimp only [v]
      linear_combination h,
    by
      have h := congrArg (fun z : R => r k⁻¹*z) hR
      rw [← map_mul, inv_mul_cancel₀ hk, map_one] at h
      dsimp only [v]
      linear_combination h⟩
  have hWUnit : IsUnit ((Polynomial.aeval v : K[X] →ₐ[K] R).toRingHom Polynomial.X) := by
    change IsUnit ((Polynomial.aeval v : K[X] →ₐ[K] R) Polynomial.X)
    rw [Polynomial.aeval_X]
    exact W.isUnit
  let g : S →ₐ[K] R := IsLocalization.Away.liftAlgHom Polynomial.X hWUnit
  let T := (IsLocalization.Away.algebraMap_isUnit (S := S) (Polynomial.X : K[X])).unit
  let u : S := ↑T
  let um : S := ↑T⁻¹
  have hT : u*um = 1 := T.mul_inv
  let X' := s d⁻¹*(u-s k*um-2*s β)
  let Y' := s ((2 : K)⁻¹)*(u+s k*um)
  have hSe : s d⁻¹ * (2*s e) = 1 := by
    rw [← map_ofNat s 2, ← map_mul, ← map_mul, show d = 2*e from rfl, inv_mul_cancel₀ hd, map_one]
  have hS₂ : s ((2 : K)⁻¹)*2 = 1 := by
    rw [← map_ofNat s 2, ← map_mul, inv_mul_cancel₀ (by norm_num : (2 : K) ≠ 0), map_one]
  have hSQ : Y'^2 = Polynomial.aeval X' q := by
    rw [algebraMap_quadratic X' (e^2) (2*e*β) c]
    have hY : 2*Y' = u+s k*um := by
      dsimp only [Y']
      linear_combination (u+s k*um)*hS₂
    have hX : 2*(s e * X' + s β) = u-s k*um := by
      dsimp only [X']
      linear_combination (u-s k*um-2*s β)*hSe
    have hK : s k = s c-(s β)^2 := by simp [k, map_sub, map_pow]
    simp only [map_pow, map_mul, map_ofNat]
    have hv : 4 * (Y'^2 - (s e * X' + s β)^2 - s k) = 0 := by
      linear_combination (2*Y'+(u+s k*um))*hY - (2*(s e*X'+s β)+(u-s k*um))*hX
        + 4*s k*hT
    have hInv : ((s ((2 : K)⁻¹))^2)*4 = 1 := by
      calc
        _ = (s ((2 : K)⁻¹)*2)^2 := by ring
        _ = 1 := by rw [hS₂, one_pow]
    have hZero := congrArg (fun z : S => ((s ((2 : K)⁻¹))^2)*z) hv
    change ((s ((2 : K)⁻¹))^2)*(4 * (Y'^2 - (s e * X' + s β)^2 - s k)) = _ at hZero
    rw [← mul_assoc, hInv, one_mul, mul_zero] at hZero
    rw [hK] at hZero
    linear_combination hZero
  let f := conicRingLift X' Y' hSQ
  have fX : f x = X' := (conicRingLift_base X' Y' hSQ _).trans (Polynomial.aeval_X _)
  have fW : f w = Y' := conicRingLift_root X' Y' hSQ
  have fC (a : K) : f (r a) = s a := f.commutes a
  have gC (a : K) : g (s a) = r a := g.commutes a
  have gT : g u = v := by
    change g (↑T : S) = v
    rw [(IsLocalization.Away.algebraMap_isUnit (S := S) _).unit_spec]
    exact (IsLocalization.Away.lift_eq (S := S) Polynomial.X hWUnit _).trans (Polynomial.aeval_X v)
  have gTm : g um = r k⁻¹*(w-y) := by
    have hMap : Units.map g.toMonoidHom T = W := by
      apply Units.ext
      exact gT
    exact congrArg (fun z : Rˣ => (↑z⁻¹ : R)) hMap
  have fV : f v = u := by
    dsimp only [v, y]
    rw [map_add f, map_add f, map_mul f, fW, fX, fC, fC]
    change s ((2 : K)⁻¹)*(u+s k*um) + (s e*(s d⁻¹*(u-s k*um-2*s β))+s β) = u
    have H : 2 * (s ((2 : K)⁻¹)*(u+s k*um) +
        (s e*(s d⁻¹*(u-s k*um-2*s β))+s β) - u) = 0 := by
      linear_combination (u+s k*um)*hS₂+(u-s k*um-2*s β)*hSe
    have h := congrArg (fun z : S => s ((2 : K)⁻¹)*z) H
    change s ((2 : K)⁻¹)*(2 * (_ - u)) = _ at h
    rw [← mul_assoc, hS₂, one_mul, mul_zero] at h
    exact sub_eq_zero.mp h
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : K[X]))
    have hU : (algebraMap K[X] S) Polynomial.X = u :=
      (IsLocalization.Away.algebraMap_isUnit (S := S) (Polynomial.X : K[X])).unit_spec.symm
    have H : (f.comp g).comp (Algebra.algHom K K[X] S) = Algebra.algHom K K[X] S := by
      apply Polynomial.algHom_ext
      change f (g (algebraMap K[X] S Polynomial.X)) = algebraMap K[X] S Polynomial.X
      rw [hU, gT, fV]
    exact congrArg AlgHom.toRingHom H
  · apply rootRingHom_ext
    · change g (f x) = x
      rw [fX]
      have hk' : r k * r k⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hk, map_one]
      have hd' : r d⁻¹ * (2*r e) = 1 := by
        rw [← map_ofNat r 2, ← map_mul, ← map_mul, show d = 2*e from rfl, inv_mul_cancel₀ hd, map_one]
      simp only [X', map_mul g, map_add g, map_sub g, map_ofNat g, gC, gT, gTm, v, y]
      linear_combination -(r d⁻¹*(w-(r e*x+r β)))*hk' + x*hd'
    · change g (f w) = w
      rw [fW]
      have hk' : r k * r k⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hk, map_one]
      have h₂ : r ((2 : K)⁻¹)*2 = 1 := by
        rw [← map_ofNat r 2, ← map_mul, inv_mul_cancel₀ (by norm_num : (2 : K) ≠ 0), map_one]
      simp only [Y', map_mul g, map_add g, gC, gT, gTm, v, y]
      linear_combination (r ((2 : K)⁻¹)*(w-(r e*x+r β)))*hk' + w*h₂

theorem conicAffineRingEquiv [IsAlgClosed K] (q : K[X]) (hdeg : q.natDegree ≤ 2)
    (hΔ : quadraticCoefficientDiscriminant q ≠ 0) :
    Nonempty (RootAlgebra q ≃ₐ[K] K[X]) ∨
      Nonempty (RootAlgebra q ≃ₐ[K] Localization.Away (Polynomial.X : K[X])) := by
  let a := q.coeff 2
  let b := q.coeff 1
  let c := q.coeff 0
  have hq : q = Q a b c := polynomial_eq_quadratic_of_natDegree_le hdeg
  change b^2-4*a*c ≠ 0 at hΔ
  rw [hq]
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro hz
      apply hΔ
      rw [ha,hz]
      ring
    rw [ha]
    exact Or.inl ⟨conicLinearRingEquiv b c hb⟩
  · obtain ⟨e,he⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
    have hE : e ≠ 0 := fun h => ha (by rw [← he, h, zero_pow (by decide)])
    let β := b/(2*e)
    have hb : 2*e*β = b := by
      dsimp only [β]
      exact mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hE)
    have hC : c-β^2 ≠ 0 := by
      intro hz
      apply hΔ
      rw [← he, ← hb, sub_eq_zero.mp hz]
      ring
    rw [← he, ← hb]
    exact Or.inr ⟨conicQuadraticRingEquiv e β c hE hC⟩

#print axioms conicLinearRingEquiv
#print axioms conicQuadraticRingEquiv
#print axioms conicAffineRingEquiv

end
end Mumford.DoubleSolid
