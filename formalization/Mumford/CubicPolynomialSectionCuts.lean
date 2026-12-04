import Mumford.CubicDivisorTransition
import Mathlib.Algebra.MvPolynomial.Equiv

/-! Polynomial equations and section cuts in the two affine base charts. -/

namespace Mumford.CubicPlaneConfiguration

open MvPolynomial Mumford.CubicDivisorTransition

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The homogeneous cubic as a polynomial over a coefficient ring. -/
def cubicPolynomialOver (A : CubicCoefficients R) (atInfinity : Bool) : MvPolynomial (Fin 6) R :=
  if atInfinity then infinityEquation (A.map C) (X 0) (X 1) (X 2) (X 3) (X 4) (X 5)
  else finiteEquation (A.map C) (X 0) (X 1) (X 2) (X 3) (X 4) (X 5)

theorem cubicPolynomialOver_map (i : R →+* S) (A : CubicCoefficients R) (b : Bool) :
    (cubicPolynomialOver A b).map i = cubicPolynomialOver (A.map i) b := by
  let m := MvPolynomial.map (σ := Fin 6) i
  have h : (A.map C).map m = (A.map i).map C := by
    cases A
    simp [CubicCoefficients.map, LinearCoefficients.map, m]
  cases b
  · change m (finiteEquation (A.map C) _ _ _ _ _ _) = _
    rw [map_finiteEquation, h]
    simp [m,cubicPolynomialOver]
  · change m (infinityEquation (A.map C) _ _ _ _ _ _) = _
    rw [map_infinityEquation, h]
    simp [m,cubicPolynomialOver]

/-- The six equations of the graph of a section, written in homogeneous
coordinates in the chosen base chart. The base-coordinate equation is
indexed by `none`. -/
def sectionCut (atInfinity : Bool) (root : R) (j : Fin 2) (v : Fin 6 → R) :
    Option (Fin 5) → R :=
  let h := if j = 0 then 0 else root
  let w : Fin 5 → R := if j = 0 then ![1,0,0,0,0] else ![1,0,-1,1,0]
  let w' : Fin 5 → R := ![h * w 0,w 1,w 2,h * w 3,0]
  if atInfinity then
    fun i => i.elim (v 0 * h - 1) (fun a => h * v a.succ - v 1 * w' a)
  else
    fun i => i.elim (v 0 - h) (fun a => v a.succ - v 1 * w a)

theorem sectionCut_map (f : R →+* S) (atInfinity : Bool) (root : R)
    (j : Fin 2) (v : Fin 6 → R) (i : Option (Fin 5)) :
    f (sectionCut atInfinity root j v i) = sectionCut atInfinity (f root) j (f ∘ v) i := by
  fin_cases j <;> cases atInfinity <;> cases i with
  | none => simp [sectionCut]
  | some i => fin_cases i <;> simp [sectionCut]

#print axioms cubicPolynomialOver_map
#print axioms sectionCut_map

end

end Mumford.CubicPlaneConfiguration
