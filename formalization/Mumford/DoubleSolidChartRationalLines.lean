import Mumford.DoubleSolidPencilLines
import Mumford.DoubleSolidScheme

/-! Polynomial lines on the actual four affine charts of the fixed
quartic double solid. -/

namespace Mumford.DoubleSolid

open MvPolynomial Mumford.Cubic Mumford.CubicPlaneConfiguration
open Mumford.DoubleSolidSplitLines
open scoped Polynomial

noncomputable section

set_option maxHeartbeats 1800000

def quarticLineCoordinates {R : Type*} [CommRing R] (p : Fin 4)
    (y : ChartCoordinate p → R) (v : BaseCoordinate p → R)
    (u w : R) : ChartCoordinate p → R[X]
  | none => Polynomial.C (y none) + Polynomial.C u * Polynomial.X + Polynomial.C w * Polynomial.X ^ 2
  | some i => Polynomial.C (y (some i)) + Polynomial.C (v i) * Polynomial.X

private def extendDirection (p : Fin 4) (v : BaseCoordinate p → ℂ) (i : Fin 4) : ℂ :=
  if h : i = p then 0 else v ⟨i,h⟩

private def branchLinePoint (x v : Fin 4 → ℂ) (i : Fin 4) : ℂ[X] :=
  Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X

private theorem branchLinear_along_line (s : IncidenceIndex → ℂ) (i : IncidenceIndex)
    (x v : Fin 4 → ℂ) :
    eval₂Hom Polynomial.C (branchLinePoint x v) (branchLinearPolynomial s i) =
      Polynomial.C (branchLinear s i x) + Polynomial.C (branchLinear s i v) * Polynomial.X := by
  cases i
  · simp only [branchLinearPolynomial, branchLinear, eval₂Hom_X', branchLinePoint]
  · simp only [branchLinearPolynomial, branchLinePoint, branchLinear, map_sum, map_mul,
      eval₂Hom_X', eval₂Hom_C, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]

private theorem branchQuartic_along_line (s : IncidenceIndex → ℂ) (k l : ℂ) (x v : Fin 4 → ℂ) :
    eval₂Hom Polynomial.C (branchLinePoint x v) (branchQuarticPencil s k l) =
      pencilInDirection k l (fun i => branchLinear s (.inl i) x) (fun i => branchLinear s (.inr i) x)
        (fun i => branchLinear s (.inl i) v) (fun i => branchLinear s (.inr i) v) := by
  simp only [branchQuarticPencil, branchQuartic, pencilInDirection, map_add, map_mul, eval₂Hom_C, map_prod,
    branchLinear_along_line]

/-- Each unramified complex point of the displayed affine quartic chart
lies on the image of a nonconstant morphism from the affine line, with
linear base coordinates and a quadratic covering coordinate. -/
theorem exists_chartLineCoordinates_through_unramified_point (s : IncidenceIndex → ℂ)
    (k l a : ℂ) (p : Fin 4)
    (y : ChartCoordinate p → ℂ) (e : BaseCoordinate p ≃ Fin 3) (hy : y none ≠ 0)
    (h : eval y (chartEquation p (branchQuarticPencil s k l) a) = 0) :
    ∃ (v : BaseCoordinate p → ℂ) (u w : ℂ), v ≠ 0 ∧
      eval₂Hom Polynomial.C (quarticLineCoordinates p y v u w)
        (chartEquation p (branchQuarticPencil s k l) a) = 0 := by
  let x := baseLift p y
  let z (j : Fin 4) : MvPolynomial (Fin 3) ℂ := if h : j = p then 0 else X (e ⟨j,h⟩)
  let d₀ (i : Fin 4) := z i
  let d₁ (i : Fin 4) := ∑ j, C ((branchPlaneRows s).entries i j) * z j
  have hz (i : Fin 4) : eval 0 (z i) = 0 := by by_cases hi : i = p <;> simp [z,hi]
  have hd₀ (i : Fin 4) : eval 0 (d₀ i) = 0 := hz i
  have hd₁ (i : Fin 4) : eval 0 (d₁ i) = 0 := by
    simp only [d₁,map_sum,map_mul,eval_C,hz,mul_zero,Finset.sum_const_zero]
  have hbase : (a * k) * (∏ i, branchLinear s (.inl i) x) +
      (a * l) * (∏ i, branchLinear s (.inr i) x) = y none ^ 2 := by
    rw [eval_chartEquation, sub_eq_zero] at h
    rw [h]
    simp only [x, branchQuarticPencil, branchQuartic, map_add, map_mul, eval_C, map_prod,
      eval_branchLinearPolynomial]
    ring
  obtain ⟨d,u,w,hd,hs⟩ := exists_split_pencil_line (y none) (a*k) (a*l) hy
    (fun i => branchLinear s (.inl i) x) (fun i => branchLinear s (.inr i) x) d₀ d₁ hd₀ hd₁ hbase
  let v (i : BaseCoordinate p) := d (e i)
  have hv : v ≠ 0 := by
    intro hv
    apply hd
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact congrFun hv j
  have hdir (i : Fin 4) : eval d (z i) = extendDirection p v i := by
    by_cases hi : i = p <;> simp [z,extendDirection,hi,v]
  have hd₀' (i : Fin 4) : eval d (d₀ i) = branchLinear s (.inl i) (extendDirection p v) := hdir i
  have hd₁' (i : Fin 4) : eval d (d₁ i) = branchLinear s (.inr i) (extendDirection p v) := by
    simp [d₁,branchLinear,map_sum,hdir]
  refine ⟨v,u,w,hv,?_⟩
  let E : MvPolynomial (ChartCoordinate p) ℂ →+* ℂ[X] :=
    eval₂Hom Polynomial.C (quarticLineCoordinates p y v u w)
  change E _ = 0
  have hE : E (chartEquation p (branchQuarticPencil s k l) a) = 0 := by
    have hB : E (bind₁ (fun i : Fin 4 => if h : i = p then 1 else X (some ⟨i,h⟩))
          (branchQuarticPencil s k l)) = eval₂Hom Polynomial.C (branchLinePoint x (extendDirection p v))
          (branchQuarticPencil s k l) := by
      change eval₂Hom Polynomial.C _ (bind₁ _ _) = eval₂Hom Polynomial.C _ _
      rw [eval₂Hom_bind₁]
      apply congrArg (fun m => eval₂Hom Polynomial.C m (branchQuarticPencil s k l))
      funext i
      by_cases hi : i = p <;> simp [x,baseLift,extendDirection,quarticLineCoordinates,branchLinePoint,hi]
    rw [chartEquation, map_sub, map_mul, map_pow, sub_eq_zero, hB, branchQuartic_along_line]
    have ha : E (C a) = Polynomial.C a := eval₂Hom_C _ _ _
    have hw : E (X none) = quarticLineCoordinates p y v u w none := eval₂Hom_X' _ _ _
    rw [ha, hw]
    change (Polynomial.C (y none) + Polynomial.C u * Polynomial.X + Polynomial.C w * Polynomial.X ^ 2) ^ 2 = _
    simp only [hd₀', hd₁'] at hs
    rw [← hs]
    simp only [pencilInDirection, map_mul]
    ring
  exact hE

/-- Each unramified point lies on the affine algebraic image of the
corresponding polynomial line. -/
theorem exists_chartLine_through_unramified_point (s : IncidenceIndex → ℂ) (k l a : ℂ) (p : Fin 4)
    (y : ChartCoordinate p → ℂ) (e : BaseCoordinate p ≃ Fin 3) (hy : y none ≠ 0)
    (h : eval y (chartEquation p (branchQuarticPencil s k l) a) = 0) :
    ∃ (v : BaseCoordinate p → ℂ) (u w : ℂ), v ≠ 0 ∧
      ∃ F : HypersurfaceAlgebra (chartEquation p (branchQuarticPencil s k l) a) →+* ℂ[X],
        ∀ i : ChartCoordinate p, F (Ideal.Quotient.mk _ (X i)) = quarticLineCoordinates p y v u w i := by
  obtain ⟨v,u,w,hv,hE⟩ := exists_chartLineCoordinates_through_unramified_point s k l a p y e hy h
  let E := eval₂Hom Polynomial.C (quarticLineCoordinates p y v u w)
  have hk : Ideal.span (Set.range fun _ : Unit => chartEquation p (branchQuarticPencil s k l) a) ≤ RingHom.ker E := by
    apply Ideal.span_le.mpr
    rintro _ ⟨_,rfl⟩
    exact hE
  refine ⟨v,u,w,hv,Ideal.Quotient.lift _ E hk,?_⟩
  intro i
  exact eval₂Hom_X' Polynomial.C _ _

#print axioms exists_chartLine_through_unramified_point

end
end Mumford.DoubleSolid
