import MumfordUpstream.GaussianWeierstrassFixedAffinePresentation

/-! Monic cubic coordinates on the line through a marked branch node. -/

namespace MumfordUpstream.GaussianWeierstrassScheme

open Mumford.Cubic

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev l (p : IncidenceIndex → ℂ) := p (.inl 0)
private abbrev r (p : IncidenceIndex → ℂ) := p (.inr 0)
private abbrev beta (p : IncidenceIndex → ℂ) (z : ℂ) := (z-l p)*(z-r p)
private abbrev alpha (p : IncidenceIndex → ℂ) (z : ℂ) := (z-l p)/(r p-l p)

variable {R : Type*} [CommRing R] [Algebra ℂ R]

private abbrev K (z : ℂ) : R := algebraMap ℂ R z

def gaussianNodeSlopeCoordinates (p : IncidenceIndex → ℂ) (s t y u x : R) : Fin 4 → R :=
  let a₀ := K (l p+r p) + y + u*x
  let a₁ := K ((r p-l p)⁻¹)*(t-1)*x - K ((r p)^2 + r p*l p + (l p)^2) + K (r p+l p)*a₀
  let a₂ := K ((l p)^3) - K ((l p)^2)*a₀ + K (l p)*a₁ - x
  ![a₀,a₁,a₂,s]

theorem fixedIncidenceValue_gaussianNodeSlope (p : IncidenceIndex → ℂ) (s t y u x : R) (z : ℂ) :
    fixedIncidenceValue (gaussianNodeSlopeCoordinates p s t y u x) z =
      K (beta p z)*(K z-y) + (1+K (alpha p z)*(t-1)-K (beta p z)*u)*x := by
  simp only [fixedIncidenceValue,gaussianNodeSlopeCoordinates,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,div_eq_mul_inv,
    map_mul,map_sub,map_add,map_pow]
  ring

theorem gaussianNodeSlope_left (p : IncidenceIndex → ℂ) (s t y u x : R) :
    fixedIncidenceValue (gaussianNodeSlopeCoordinates p s t y u x) (l p) = x := by
  rw [fixedIncidenceValue_gaussianNodeSlope]
  simp [alpha,beta]

theorem gaussianNodeSlope_right (p : IncidenceIndex → ℂ) (hp : Function.Injective p) (s t y u x : R) :
    fixedIncidenceValue (gaussianNodeSlopeCoordinates p s t y u x) (r p) = t*x := by
  rw [fixedIncidenceValue_gaussianNodeSlope]
  have h : alpha p (r p) = 1 := div_self (sub_ne_zero.mpr (hp.ne (by decide)))
  rw [h]
  simp [beta]

theorem gaussianNodeSlopeCoordinates_zero (p : IncidenceIndex → ℂ) (s t y u x : R) :
    gaussianNodeSlopeCoordinates p s t y u x 0 = K (l p+r p) + y + u*x := rfl

theorem gaussianNodeSlopeCoordinates_three (p : IncidenceIndex → ℂ) (s t y u x : R) :
    gaussianNodeSlopeCoordinates p s t y u x 3 = s := rfl

theorem gaussianNodeSlopeCoordinates_map {S : Type*} [CommRing S] [Algebra ℂ S]
    (p : IncidenceIndex → ℂ) (f : R →ₐ[ℂ] S) (s t y u x : R) (i : Fin 4) :
    f (gaussianNodeSlopeCoordinates p s t y u x i) =
      gaussianNodeSlopeCoordinates p (f s) (f t) (f y) (f u) (f x) i := by
  fin_cases i <;> simp [gaussianNodeSlopeCoordinates, f.commutes]

private theorem fixedIncidenceValue_ext (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (a b : Fin 4 → R) (h₀ : a 0 = b 0) (h₃ : a 3 = b 3)
    (hL : fixedIncidenceValue a (l p) = fixedIncidenceValue b (l p))
    (hR : fixedIncidenceValue a (r p) = fixedIncidenceValue b (r p)) : a = b := by
  have hUnit : IsUnit (K (r p) - K (l p) : R) := by
    rw [← map_sub]
    exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hp.ne (by decide)))).map (algebraMap ℂ R)
  unfold fixedIncidenceValue at hL hR
  rw [h₀] at hL hR
  have h₁' : (a 1 - b 1)*(K (r p) - K (l p)) = 0 := by
    linear_combination hR-hL
  have h₁ : a 1 = b 1 := sub_eq_zero.mp (hUnit.mul_right_cancel (h₁'.trans (zero_mul _).symm))
  rw [h₁] at hL
  have h₂ : a 2 = b 2 := by linear_combination -hL
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

/-- The recovered slope description returns the original four marked
coordinates of the Weierstrass quotient. -/
theorem gaussianNodeSlopeCoordinates_recover (p : IncidenceIndex → ℂ) (hp : Function.Injective p)
    (a : Fin 4 → R) (t y u x : R) (hx : fixedIncidenceValue a (l p) = x)
    (ht : fixedIncidenceValue a (r p) = t*x) (hu : a 0 = K (l p+r p) + y + u*x) :
    gaussianNodeSlopeCoordinates p (a 3) t y u x = a := by
  apply fixedIncidenceValue_ext p hp
  · exact hu.symm
  · rfl
  · rw [gaussianNodeSlope_left,hx]
  · rw [gaussianNodeSlope_right p hp,ht]

#print axioms fixedIncidenceValue_gaussianNodeSlope
#print axioms gaussianNodeSlopeCoordinates_recover

end
end MumfordUpstream.GaussianWeierstrassScheme
