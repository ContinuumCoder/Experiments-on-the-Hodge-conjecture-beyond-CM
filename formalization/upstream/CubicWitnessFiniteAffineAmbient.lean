import MumfordUpstream.CubicAlgebraicEquations
import Mumford.CubicToricAmpleCenter

/-! The original affine chart containing both witness singularities,
in the order of the five coordinates used for the framed equations. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicEquations
open Mumford.Cubic.Toric Mumford.CubicDivisorTransition
open OAI.AlgebraicGeometry.SheafCohomology.Projective
open SpaceChart.MvPolynomial

noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
set_option maxHeartbeats 5200000

abbrev WitnessFibreIndex := {i : Fin 5 // i ≠ 0}

def witnessAffineIndex : Fin 5 ≃ Option WitnessFibreIndex where
  toFun i := if h : i = 0 then none else some ⟨i,h⟩
  invFun
    | none => 0
    | some i => i.val
  left_inv i := by by_cases hi : i = 0 <;> simp [hi]
  right_inv i := by cases i with | none => simp | some i => simp [i.property]

def witnessAffinePolynomialEquiv :
    NewtonAmbientRing ≃ₐ[ℂ] MvPolynomial WitnessFibreIndex chartBase :=
  (renameEquiv ℂ witnessAffineIndex).trans (optionEquivRight ℂ WitnessFibreIndex)

private abbrev finiteFibreGrading := homogeneousSubmodule (Fin 5) chartBase

private abbrev finiteFibreCoordinate : MvPolynomial (Fin 5) chartBase := X 0

private abbrev finiteFibreCoordinate_mem : finiteFibreCoordinate ∈ finiteFibreGrading 1 :=
  X_mem_homogeneousSubmodule_one chartBase 0

private def finiteFibreOpenIso :=
  Proj.basicOpenIsoSpec finiteFibreGrading finiteFibreCoordinate finiteFibreCoordinate_mem one_pos

def witnessFiniteAffineEmbedding : Spec (CommRingCat.of NewtonAmbientRing) ⟶ cubicAmbientScheme :=
  Spec.map witnessAffinePolynomialEquiv.toRingEquiv.toCommRingCatIso.inv ≫
    Spec.map (chartRingEquiv chartBase (0 : Fin 5)).toCommRingCatIso.hom ≫
      finiteFibreOpenIso.inv ≫ (Proj.basicOpen finiteFibreGrading finiteFibreCoordinate).ι ≫ chartImmersion false

instance witnessFiniteAffineEmbedding_isOpenImmersion : IsOpenImmersion witnessFiniteAffineEmbedding := by
  unfold witnessFiniteAffineEmbedding
  infer_instance

/-- The dehomogenized polynomial of the algebraic divisor in the
original finite affine chart. -/
def witnessFiniteAffineEquation (A : CubicCoefficients ℂ) : NewtonAmbientRing :=
  witnessAffinePolynomialEquiv.symm
    (dehomogenizeAux chartBase (0 : Fin 5) (finiteHomogeneousCubic A))

private theorem witnessAffinePolynomialEquiv_base :
    witnessAffinePolynomialEquiv (X 0) = C Polynomial.X := by
  simp [witnessAffinePolynomialEquiv,witnessAffineIndex]

private theorem witnessAffinePolynomialEquiv_fibre (i : Fin 5) (hi : i ≠ 0) :
    witnessAffinePolynomialEquiv (X i) = X ⟨i,hi⟩ := by
  simp [witnessAffinePolynomialEquiv,witnessAffineIndex,hi]

private theorem witnessAffinePolynomialEquiv_constant (c : ℂ) :
    witnessAffinePolynomialEquiv (C c) = C (Polynomial.C c) :=
  AlgEquiv.commutes witnessAffinePolynomialEquiv c

theorem witnessFiniteAffineEquation_formula (A : CubicCoefficients ℂ) :
    witnessFiniteAffineEquation A =
      finiteEquation (A.map C) (X 0) 1 (X 1) (X 2) (X 3) (X 4) := by
  apply witnessAffinePolynomialEquiv.injective
  rw [witnessFiniteAffineEquation,witnessAffinePolynomialEquiv.apply_symm_apply]
  change dehomogenizeAux chartBase 0 (finiteEquation (A.map (C.comp Polynomial.C)) (C Polynomial.X)
    (X 0) (X 1) (X 2) (X 3) (X 4)) = witnessAffinePolynomialEquiv.toRingEquiv.toRingHom
      (finiteEquation (A.map C) (X 0) 1 (X 1) (X 2) (X 3) (X 4))
  rw [map_finiteEquation,map_finiteEquation]
  simp only [dehomogenizeAux_C,dehomogenizeAux_X_self,
    dehomogenizeAux_X_ne chartBase 0 (by decide : (1 : Fin 5) ≠ 0),
    dehomogenizeAux_X_ne chartBase 0 (by decide : (2 : Fin 5) ≠ 0),
    dehomogenizeAux_X_ne chartBase 0 (by decide : (3 : Fin 5) ≠ 0),
    dehomogenizeAux_X_ne chartBase 0 (by decide : (4 : Fin 5) ≠ 0),
    witnessAffinePolynomialEquiv_base,
    witnessAffinePolynomialEquiv_fibre 1 (by decide),witnessAffinePolynomialEquiv_fibre 2 (by decide),
    witnessAffinePolynomialEquiv_fibre 3 (by decide),witnessAffinePolynomialEquiv_fibre 4 (by decide),map_one]
  congr 1
  all_goals first
  | exact witnessAffinePolynomialEquiv_base.symm
  | exact (witnessAffinePolynomialEquiv_fibre _ (by decide)).symm
  | cases A
    simp [CubicCoefficients.map,LinearCoefficients.map,dehomogenizeAux_C,witnessAffinePolynomialEquiv_constant]

#print axioms witnessFiniteAffineEmbedding_isOpenImmersion
#print axioms witnessFiniteAffineEquation_formula

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
