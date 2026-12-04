import Mumford.DoubleSolidScheme
import Mumford.QuadraticCoverEtale

/-! Each actual quartic double-solid chart is the spectrum of the finite
free quadratic cover algebra over the corresponding projective base chart. -/

namespace Mumford.DoubleSolid

open MvPolynomial Module Mumford.QuadraticCover

noncomputable section

abbrev BaseAlgebra (p : Fin 4) := MvPolynomial (BaseCoordinate p) ℂ

def branchInChart (p : Fin 4) (F : MvPolynomial (Fin 4) ℂ) : BaseAlgebra p :=
  bind₁ (fun i => if h : i = p then 1 else X ⟨i,h⟩) F

private theorem chart_dehom_optionEquiv (p : Fin 4) (F : MvPolynomial (Fin 4) ℂ) (a : ℂ) :
    optionEquivLeft ℂ (BaseCoordinate p) (chartEquation p F a) =
      rootEquation (C a * branchInChart p F) := by
  let E := optionEquivLeft ℂ (BaseCoordinate p)
  let g (i : Fin 4) : MvPolynomial (ChartCoordinate p) ℂ := if h : i = p then 1 else X (some ⟨i,h⟩)
  let t (i : Fin 4) : BaseAlgebra p := if h : i = p then 1 else X ⟨i,h⟩
  have h₁ (i : Fin 4) : E (g i) = Polynomial.C (t i) := by
    by_cases h : i = p <;> simp [g,t,h,E]
  have he (x : MvPolynomial (Fin 4) ℂ) : E (bind₁ g x) = Polynomial.C (bind₁ t x) := by
    induction x using MvPolynomial.induction_on with
    | C k => simp [E]
    | add x y hx hy => simp [hx,hy]
    | mul_X x i hx => simp [hx,h₁]
  change E (X none ^ 2 - C a * bind₁ g F) = _
  simp [E,he,rootEquation,branchInChart,t]

/-- The affine ring presentation used in the Jacobian proof agrees with
the intrinsic quadratic algebra above the specified affine base chart. -/
def chartQuadraticAlgEquiv (p : Fin 4) (F : MvPolynomial (Fin 4) ℂ) (a : ℂ) :
    HypersurfaceAlgebra (chartEquation p F a) ≃ₐ[ℂ] RootAlgebra (C a * branchInChart p F) := by
  let E := optionEquivLeft ℂ (BaseCoordinate p)
  let q := chartEquation p F a
  change (MvPolynomial (ChartCoordinate p) ℂ ⧸ Ideal.span (Set.range (fun _ : Unit => q))) ≃ₐ[ℂ]
    (Polynomial (BaseAlgebra p) ⧸ Ideal.span {rootEquation (C a * branchInChart p F)})
  refine Ideal.quotientEquivAlg _ _ E ?_
  rw [Ideal.map_span, ← Set.range_comp']
  simp [chart_dehom_optionEquiv,E,q]

/-- The quadratic algebra has the degree-two basis over the chart of the
base, including at the branch divisor. -/
def chartQuadraticBasis (p : Fin 4) (F : MvPolynomial (Fin 4) ℂ) (a : ℂ) :
    Basis (Fin 2) (BaseAlgebra p) (RootAlgebra (C a * branchInChart p F)) := twoBasis _

#print axioms chartQuadraticAlgEquiv
#print axioms chartQuadraticBasis

end

end Mumford.DoubleSolid
