import Mumford.AffineConicInterpolation
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.MvPolynomial.Eval

/-! Interpolation in the affine chart of a conic over affine space. -/

namespace Mumford

open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {k : Type*} [Field k]

private abbrev R (d : k[X]) := Localization.Away d
private abbrev i (d : k[X]) := algebraMap k[X] (R d)

private def endpoint (d : k[X]) (t : k) (ht : d.eval t ≠ 0) : R d →ₐ[k] k :=
  IsLocalization.Away.liftAlgHom d
    (show IsUnit (Polynomial.aeval t d) from by
      change IsUnit (d.eval t)
      exact isUnit_iff_ne_zero.mpr ht)

private theorem endpoint_eval (d : k[X]) (t : k) (ht : d.eval t ≠ 0) (f : k[X]) :
    endpoint d t ht (i d f) = f.eval t := by
  change IsLocalization.Away.liftAlgHom d _ (i d f) = _
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

private def denominatorInverse (d : k[X]) : R d :=
  ↑((IsLocalization.Away.algebraMap_isUnit (S := R d) d).unit⁻¹)

private theorem denominatorInverse_mul (d : k[X]) :
    denominatorInverse d * i d d = 1 := by
  let h := IsLocalization.Away.algebraMap_isUnit (S := R d) d
  change (↑h.unit⁻¹ : R d) * i d d = 1
  exact (congrArg (fun x : R d => (↑h.unit⁻¹ : R d) * x) h.unit_spec.symm).trans h.unit.inv_mul

private theorem endpoint_fraction (d f : k[X]) (t y : k) (ht : d.eval t ≠ 0)
    (h : f.eval t = y * d.eval t) :
    endpoint d t ht (i d f * denominatorInverse d) = y := by
  apply (mul_left_inj' ht).mp
  rw [← endpoint_eval d t ht d, ← map_mul, mul_assoc, denominatorInverse_mul,
    mul_one, endpoint_eval, h]
  rw [endpoint_eval]

variable {ι : Type*}

private def affineLineCoordinates (z₀ z₁ : ι → k) (j : ι) : k[X] :=
  Polynomial.C (z₀ j) + Polynomial.C (z₁ j - z₀ j) * Polynomial.X

private theorem eval_aeval_affineLineCoordinates (z₀ z₁ : ι → k) (t : k) (q : MvPolynomial ι k) :
    (MvPolynomial.aeval (affineLineCoordinates z₀ z₁) q).eval t =
      MvPolynomial.eval (fun j => z₀ j + (z₁ j - z₀ j) * t) q := by
  change ((Polynomial.aeval t).comp (MvPolynomial.aeval (affineLineCoordinates z₀ z₁))) q =
    MvPolynomial.aeval (fun j => z₀ j + (z₁ j - z₀ j) * t) q
  congr 1
  apply MvPolynomial.algHom_ext
  intro j
  simp [affineLineCoordinates]

variable [CharZero k] [IsAlgClosed k]

/-- The localized polynomial coordinates of the interpolating curve. -/
theorem exists_localizedAffineConic_interpolation (a b c : MvPolynomial ι k)
    (z₀ z₁ : ι → k) (x₀ w₀ x₁ w₁ : k)
    (hΔ₀ : (MvPolynomial.eval z₀ b)^2 - 4 * MvPolynomial.eval z₀ a * MvPolynomial.eval z₀ c ≠ 0)
    (hΔ₁ : (MvPolynomial.eval z₁ b)^2 - 4 * MvPolynomial.eval z₁ a * MvPolynomial.eval z₁ c ≠ 0)
    (h₀ : w₀ ^ 2 = MvPolynomial.eval z₀ a * x₀^2 + MvPolynomial.eval z₀ b * x₀ + MvPolynomial.eval z₀ c)
    (h₁ : w₁ ^ 2 = MvPolynomial.eval z₁ a * x₁^2 + MvPolynomial.eval z₁ b * x₁ + MvPolynomial.eval z₁ c) :
    ∃ (d : k[X]) (z : ι → R d) (x w : R d) (e₀ e₁ : R d →ₐ[k] k),
      w ^ 2 = MvPolynomial.aeval z a * x^2 + MvPolynomial.aeval z b * x + MvPolynomial.aeval z c ∧
      (∀ f : k[X], e₀ (i d f) = f.eval 0) ∧ (∀ f : k[X], e₁ (i d f) = f.eval 1) ∧
      (∀ j, e₀ (z j) = z₀ j) ∧ (∀ j, e₁ (z j) = z₁ j) ∧
      e₀ x = x₀ ∧ e₀ w = w₀ ∧ e₁ x = x₁ ∧ e₁ w = w₁ ∧
      ∀ j, z₀ j = z₁ j → z j = algebraMap k (R d) (z₀ j) := by
  let L := affineLineCoordinates z₀ z₁
  let Ev : MvPolynomial ι k →ₐ[k] k[X] := MvPolynomial.aeval L
  have ev₀ (f : MvPolynomial ι k) : (Ev f).eval 0 = MvPolynomial.eval z₀ f := by
    simpa [Ev,L] using eval_aeval_affineLineCoordinates z₀ z₁ 0 f
  have ev₁ (f : MvPolynomial ι k) : (Ev f).eval 1 = MvPolynomial.eval z₁ f := by
    simpa [Ev,L] using eval_aeval_affineLineCoordinates z₀ z₁ 1 f
  obtain ⟨n,v,d,hd₀,hd₁,hq,hn₀,hv₀,hn₁,hv₁⟩ :=
    exists_affineConic_rational_interpolation (Ev a) (Ev b) (Ev c)
      (by simpa only [ev₀] using hΔ₀) (by simpa only [ev₁] using hΔ₁)
      x₀ w₀ x₁ w₁ (by simpa only [ev₀] using h₀) (by simpa only [ev₁] using h₁)
  let Z (j : ι) := i d (L j)
  let q := denominatorInverse d
  have hu : q * i d d = 1 := denominatorInverse_mul d
  refine ⟨d,Z,i d n * q,i d v * q,endpoint d 0 hd₀,endpoint d 1 hd₁,?_,
    endpoint_eval _ _ _,endpoint_eval _ _ _,?_,?_,endpoint_fraction d n 0 x₀ hd₀ hn₀,
    endpoint_fraction d v 0 w₀ hd₀ hv₀,endpoint_fraction d n 1 x₁ hd₁ hn₁,
    endpoint_fraction d v 1 w₁ hd₁ hv₁,?_⟩
  · have hMap (f : MvPolynomial ι k) : i d (Ev f) = MvPolynomial.aeval Z f := by
      change ((Algebra.algHom k k[X] (R d)).comp Ev) f = _
      congr 1
      apply MvPolynomial.algHom_ext
      intro j
      change (Algebra.algHom k k[X] (R d)) (Ev (MvPolynomial.X j)) = MvPolynomial.aeval Z (MvPolynomial.X j)
      rw [show Ev (MvPolynomial.X j) = L j from MvPolynomial.aeval_X _ _, MvPolynomial.aeval_X]
      rfl
    have hq' := congrArg (i d) hq
    simp only [map_pow,map_add,map_mul,hMap] at hq'
    rw [mul_pow,hq']
    calc
      _ = MvPolynomial.aeval Z a * (i d n * q)^2 +
          MvPolynomial.aeval Z b * (i d n * q) * (q * i d d) +
          MvPolynomial.aeval Z c * (q * i d d)^2 := by ring
      _ = _ := by rw [hu,mul_one,one_pow,mul_one]
  · intro j
    rw [show Z j = i d (L j) from rfl,endpoint_eval]
    simp [L,affineLineCoordinates]
  · intro j
    rw [show Z j = i d (L j) from rfl,endpoint_eval]
    simp [L,affineLineCoordinates]
  · intro j hEq
    have H : L j = Polynomial.C (z₀ j) := by simp [L,affineLineCoordinates,← hEq]
    rw [show Z j = i d (L j) from rfl,H]
    exact (IsScalarTower.algebraMap_apply k k[X] (R d) (z₀ j)).symm

#print axioms exists_localizedAffineConic_interpolation

end
end Mumford
