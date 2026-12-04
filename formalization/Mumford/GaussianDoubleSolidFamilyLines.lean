import Mumford.AffinePolynomialCurveFamily
import Mumford.DoubleSolidChartRationalLines
import Mumford.DominantPolynomialFamily

/-! The fixed Gaussian fourfold is covered by polynomial lines in its
quartic double solid fibres over the elliptic parameter. -/

namespace Mumford.DoubleSolid

open MvPolynomial Mumford.Cubic Mumford.CubicPlaneConfiguration
open scoped Polynomial

noncomputable section

set_option maxHeartbeats 2300000

abbrev GaussianFibreCoordinate (p : Fin 4) := Option (ChartCoordinate p)
abbrev GaussianFibreLineParameter (p : Fin 4) :=
  Option (ChartCoordinate p ⊕ (BaseCoordinate p ⊕ Fin 2))

/-- On a base projective chart this is the fixed Gaussian equation
in the coordinates of the quartic double solid of the manuscript. -/
def gaussianFibreEquation (branch : IncidenceIndex → ℂ) (c : ℂ) (p : Fin 4) :
    MvPolynomial (GaussianFibreCoordinate p) ℂ :=
  let s := X none
  let w := X (some none)
  let extend (j : Fin 4) := if h : j = p then 1 else X (some (some ⟨j,h⟩))
  let P := bind₁ extend (branchQuartic branch Sum.inl)
  let Q := bind₁ extend (branchQuartic branch Sum.inr)
  w ^ 2 - C c * s * (s - 1) * (C c ^ 2 * s * P + (s - 1) * Q)

private theorem eval_gaussianFibreEquation {R : Type*} [CommRing R] (φ : ℂ →+* R)
    (branch : IncidenceIndex → ℂ) (c s : ℂ) (p : Fin 4) (y : ChartCoordinate p → R) :
    eval₂Hom φ (fun | none => φ s | some j => y j) (gaussianFibreEquation branch c p) =
      eval₂Hom φ y (chartEquation p (branchQuarticPencil branch (c^2*s) (s-1)) (c*s*(s-1))) := by
  let a (j : Fin 4) : MvPolynomial (GaussianFibreCoordinate p) ℂ :=
    if h : j = p then 1 else X (some (some ⟨j,h⟩))
  let b (j : Fin 4) : MvPolynomial (ChartCoordinate p) ℂ :=
    if h : j = p then 1 else X (some ⟨j,h⟩)
  let E := eval₂Hom φ (fun | (none : GaussianFibreCoordinate p) => φ s | some j => y j)
  let H := eval₂Hom φ y
  have hEq (G : MvPolynomial (Fin 4) ℂ) : E (bind₁ a G) = H (bind₁ b G) := by
    change eval₂Hom φ _ (bind₁ _ G) = eval₂Hom φ _ (bind₁ _ G)
    rw [eval₂Hom_bind₁,eval₂Hom_bind₁]
    apply congrArg (fun w => eval₂Hom φ w G)
    funext j
    by_cases h : j = p <;> simp [a,b,h]
  change E _ = H _
  unfold gaussianFibreEquation chartEquation
  change E (X (some none)^2 - C c * X none * (X none - 1) *
    (C c ^ 2 * X none * bind₁ a (branchQuartic branch Sum.inl) +
    (X none - 1) * bind₁ a (branchQuartic branch Sum.inr))) = _
  have hbind : (bind₁ b) (branchQuarticPencil branch (c^2*s) (s-1)) =
    C (c^2*s) * bind₁ b (branchQuartic branch Sum.inl) +
      C (s-1) * bind₁ b (branchQuartic branch Sum.inr) := by
    simp [branchQuarticPencil]
  change _ = H (X none^2 - C (c*s*(s-1)) * bind₁ b (branchQuarticPencil branch (c^2*s) (s-1)))
  rw [hbind]
  simp only [map_mul,map_add,map_sub,map_pow,map_one,hEq]
  simp [E,H]

def gaussianFibreLineCoordinates (p : Fin 4) :
    GaussianFibreCoordinate p → (MvPolynomial (GaussianFibreLineParameter p) ℂ)[X]
  | none => Polynomial.C (X none)
  | some j => quarticLineCoordinates p
      (fun k => X (some (.inl k))) (fun k => X (some (.inr (.inl k))))
      (X (some (.inr (.inr 0)))) (X (some (.inr (.inr 1)))) j

private theorem gaussianFibreLineParameterExists (branch : IncidenceIndex → ℂ) (c : ℂ)
    (p : Fin 4) (e : BaseCoordinate p ≃ Fin 3) (y : GaussianFibreCoordinate p → ℂ)
    (h : eval y (gaussianFibreEquation branch c p) = 0) (hy : y (some none) ≠ 0) :
    ∃ χ : PolynomialCurveFamilyRing (gaussianFibreEquation branch c p) (gaussianFibreLineCoordinates p) →+* ℂ,
      ((Polynomial.eval₂RingHom χ 0).comp (polynomialCurveFamilyEvaluation (gaussianFibreEquation branch c p)
        (gaussianFibreLineCoordinates p))).comp (Ideal.Quotient.mk _) = eval y := by
  let s := y none
  let x (i : ChartCoordinate p) := y (some i)
  have hy₀ : eval x (chartEquation p (branchQuarticPencil branch (c^2*s) (s-1)) (c*s*(s-1))) = 0 := by
    have h' := eval_gaussianFibreEquation (RingHom.id ℂ) branch c s p x
    have he : (fun | (none : GaussianFibreCoordinate p) => s | some j => x j) = y := by
      funext i
      cases i <;> rfl
    change eval (fun | (none : GaussianFibreCoordinate p) => s | some j => x j)
      (gaussianFibreEquation branch c p) = eval x _ at h'
    rw [he,h] at h'
    exact h'.symm
  obtain ⟨v,u,w,_,hline⟩ := exists_chartLineCoordinates_through_unramified_point branch
    (c^2*s) (s-1) (c*s*(s-1)) p x e hy hy₀
  let t : GaussianFibreLineParameter p → ℂ := fun
    | none => s
    | some j => Sum.elim x (Sum.elim v ![u,w]) j
  have ht : (fun i => (gaussianFibreLineCoordinates p i).map (eval t)) =
      (fun | (none : GaussianFibreCoordinate p) => Polynomial.C s | some j => quarticLineCoordinates p x v u w j) := by
    funext i
    cases i with
    | none => simp [gaussianFibreLineCoordinates,t]
    | some i => cases i <;> simp [gaussianFibreLineCoordinates,quarticLineCoordinates,t]
  apply polynomialCurveFamilySpecialization _ _ t y
  · rw [ht, eval_gaussianFibreEquation]
    exact hline
  · intro i
    change ((fun j => (gaussianFibreLineCoordinates p j).map (eval t)) i).eval 0 = y i
    rw [ht]
    cases i with
    | none => simp [s]
    | some i => cases i <;> simp [quarticLineCoordinates,x]

/-- Over a single integral parameter scheme the polynomial lines
dominate the actual affine chart of a fixed Gaussian fourfold. -/
theorem exists_integralPolynomialFamily_gaussianFibre (branch : IncidenceIndex → ℂ) (c : ℂ)
    (p : Fin 4) (e : BaseCoordinate p ≃ Fin 3) :
    let F := gaussianFibreEquation branch c p
    let u := gaussianFibreLineCoordinates p
    ∀ [IsDomain (HypersurfaceAlgebra F)], Ideal.Quotient.mk _ (X (some none)) ≠ (0 : HypersurfaceAlgebra F) →
      ∃ I : Ideal (PolynomialCurveFamilyRing F u), I.IsPrime ∧
        Function.Injective ((Polynomial.mapRingHom (Ideal.Quotient.mk I)).comp (polynomialCurveFamilyEvaluation F u)) := by
  intro F u _ hw
  apply exists_parameterPrime_preserving_injectivity
  apply polynomialCurveFamilyEvaluation_injective F (X (some none)) u hw
  intro y h hy
  exact gaussianFibreLineParameterExists branch c p e y h ((eval_X (f := y) (some none)).symm ▸ hy)

#print axioms exists_integralPolynomialFamily_gaussianFibre

end
end Mumford.DoubleSolid
