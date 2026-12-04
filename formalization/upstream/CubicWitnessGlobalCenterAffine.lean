import MumfordUpstream.CubicWitnessFiniteAffineAmbient
import MumfordUpstream.CubicNativeMovingGerm
import Mumford.CubicAffinePolynomialFrame
import Mumford.CubicNewtonCenterEtale
import MumfordUpstream.CubicNewtonCenterSign

/-! Transport both local Newton centers to the actual common affine
open of the compact cubic ambient scheme. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open MumfordUpstream.CubicAnalyticJets

noncomputable section
set_option maxHeartbeats 5600000
set_option maxRecDepth 9500

private def newtonToBranchOrder : Coordinates 5 ≃ₗ[ℂ] Coordinates 5 where
  toFun x := x ∘ (![(1 : Fin 5),2,3,4,0] : Fin 5 → Fin 5)
  invFun x := x ∘ (![(4 : Fin 5),0,1,2,3] : Fin 5 → Fin 5)
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv x := by funext i; fin_cases i <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)

private abbrev frameLinear (j : Fin 2) : Coordinates 5 ≃ₗ[ℂ] Coordinates 5 :=
  newtonToBranchOrder.trans (movingFrameEquiv (witnessRows ℂ) 8 h₀ h₁ hA hdet j).toLinearEquiv

def witnessFramePolynomialEquiv (j : Fin 2) : NewtonAmbientRing ≃ₐ[ℂ] NewtonAmbientRing :=
  affineFramePolynomialEquiv (frameLinear h₀ h₁ hA hdet j) (actualFramedCenter (witnessRows ℂ) 8 j)

set_option maxHeartbeats 350000 in
private theorem newtonToBranchOrder_deck (x : Coordinates 5) :
    newtonToBranchOrder (deckCoordinate 0 x) = deckCoordinate 4 (newtonToBranchOrder x) := by
  funext i
  fin_cases i <;> simp [newtonToBranchOrder, deckCoordinate]

set_option maxHeartbeats 350000 in
private theorem movingFrame_deck (j : Fin 2) (x : Coordinates 5) :
    movingFrameEquiv (witnessRows ℂ) 8 h₀ h₁ hA hdet j (deckCoordinate 4 x) =
      deckCoordinate 4 (movingFrameEquiv (witnessRows ℂ) 8 h₀ h₁ hA hdet j x) := by
  funext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · change movingFrameEquiv (witnessRows ℂ) 8 h₀ h₁ hA hdet j (deckCoordinate 4 x) (Fin.last 4) =
      -(movingFrameEquiv (witnessRows ℂ) 8 h₀ h₁ hA hdet j x (Fin.last 4))
    rw [movingFrameEquiv_last, movingFrameEquiv_last]
    simp [deckCoordinate]
  · have hk (m : Fin 4) : m.castSucc ≠ (4 : Fin 5) := Fin.castSucc_ne_last m
    simp only [movingFrameEquiv_castSucc, deckCoordinate, ite_eq_right (hk _)]

set_option maxHeartbeats 500000 in
/-- The finite affine covering sign on the original witness changes only
the normalized covering coordinate after the actual translated frame. -/
theorem witnessFramePolynomialEquiv_deck (j : Fin 2) (f : NewtonAmbientRing) :
    witnessFramePolynomialEquiv h₀ h₁ hA hdet j (deckPolynomial 4 f) =
      deckPolynomial 0 (witnessFramePolynomialEquiv h₀ h₁ hA hdet j f) := by
  apply MvPolynomial.funext
  intro x
  rw [witnessFramePolynomialEquiv, eval_deckPolynomial, eval_affineFramePolynomialEquiv,
    eval_affineFramePolynomialEquiv, eval_deckPolynomial]
  apply congrArg (fun y => eval y f)
  have hn : frameLinear h₀ h₁ hA hdet j (deckCoordinate 0 x) =
      deckCoordinate 4 (frameLinear h₀ h₁ hA hdet j x) := by
    change movingFrameEquiv (witnessRows ℂ) 8 h₀ h₁ hA hdet j (newtonToBranchOrder (deckCoordinate 0 x)) = _
    rw [newtonToBranchOrder_deck, movingFrame_deck]
    rfl
  rw [hn]
  have hz : actualFramedCenter (witnessRows ℂ) 8 j 4 = 0 := by fin_cases j <;> rfl
  funext i
  by_cases hi : i = 4
  · subst i
    simp [deckCoordinate, Pi.add_apply, hz]
  · simp [deckCoordinate, Pi.add_apply, hi]

private theorem eval_unframedMoving (j : Fin 2) (x : Coordinates 5) :
    eval (actualFramedCenter (witnessRows ℂ) 8 j + x)
      (witnessFiniteAffineEquation (coefficients (witnessRows ℂ) 8)) =
        eval x (unframedMovingEquation (witnessRows ℂ) 8 j) := by
  rw [witnessFiniteAffineEquation_formula,unframedMovingEquation,map_finiteEquation,map_finiteEquation]
  have hS (u : Coordinates 5) :
      (((coefficients (witnessRows ℂ) 8).map C).map (eval u)) = coefficients (witnessRows ℂ) 8 := by
    generalize coefficients (witnessRows ℂ) (8 : ℂ) = A
    cases A
    simp [CubicCoefficients.map,LinearCoefficients.map]
  rw [hS,hS]
  have hz : actualFramedCenter (witnessRows ℂ) 8 j 4 = 0 := by fin_cases j <;> rfl
  simp [Pi.add_apply,hz,add_comm]

theorem witnessFramePolynomialEquiv_equation (j : Fin 2) :
    witnessFramePolynomialEquiv h₀ h₁ hA hdet j
      (witnessFiniteAffineEquation (coefficients (witnessRows ℂ) 8)) =
    X (variableIndex .z)^2 +
      rename branchNewtonIndex (actualFramedBranchEquation (witnessRows ℂ) 8 h₀ h₁ hA hdet j) := by
  apply MvPolynomial.funext
  intro y
  rw [witnessFramePolynomialEquiv,eval_affineFramePolynomialEquiv,eval_unframedMoving]
  change eval (movingFrameEquiv (witnessRows ℂ) 8 h₀ h₁ hA hdet j (newtonToBranchOrder y)) _ = _
  rw [unframedMovingEquation_eval_frame]
  simp only [map_add,map_pow,eval_X,eval_rename]
  congr 2
  congr 1
  funext i
  fin_cases i <;> rfl

theorem witnessCorrectedPolynomial_equation (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ) :
    newtonCorrection D (witnessFramePolynomialEquiv h₀ h₁ hA hdet j
      (witnessFiniteAffineEquation (coefficients (witnessRows ℂ) 8))) =
        rename variableIndex (X NewtonVariable.z^2 + rename branchToNewton
          (branchCorrection D (actualFramedBranchEquation (witnessRows ℂ) 8 h₀ h₁ hA hdet j))) := by
  rw [witnessFramePolynomialEquiv_equation,newtonCorrection_apply_equation]
  simp only [map_add,map_pow,rename_X,rename_rename]

def witnessAffineCenter (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ) : Ideal NewtonAmbientRing :=
  (correctedOriginCenter D).comap (witnessFramePolynomialEquiv h₀ h₁ hA hdet j).toRingHom

theorem witnessAffineCenter_map (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ) :
    (witnessAffineCenter h₀ h₁ hA hdet j D).map (witnessFramePolynomialEquiv h₀ h₁ hA hdet j).toRingHom =
      correctedOriginCenter D :=
  Ideal.map_comap_of_surjective _ (witnessFramePolynomialEquiv h₀ h₁ hA hdet j).surjective _

set_option maxHeartbeats 350000 in
theorem witnessAffineCenter_comap_deck (j : Fin 2) (D : Fin 4 → BranchPolynomial ℂ) :
    (witnessAffineCenter h₀ h₁ hA hdet j D).comap (deckPolynomial 4).toRingHom =
      witnessAffineCenter h₀ h₁ hA hdet j D := by
  let e := witnessFramePolynomialEquiv h₀ h₁ hA hdet j
  let S := correctedOriginCenter D
  let d4 := (deckPolynomial 4).toRingHom
  let d0 := (deckPolynomial 0).toRingHom
  have he : e.toRingHom.comp d4 = d0.comp e.toRingHom :=
    RingHom.ext (witnessFramePolynomialEquiv_deck h₀ h₁ hA hdet j)
  have hI : S.comap d0 = S := correctedOriginCenter_comap_deckPolynomial D
  change (S.comap e.toRingHom).comap d4 = S.comap e.toRingHom
  calc
    _ = S.comap (e.toRingHom.comp d4) := Ideal.comap_comap _ _
    _ = S.comap (d0.comp e.toRingHom) := congrArg S.comap he
    _ = (S.comap d0).comap e.toRingHom := (Ideal.comap_comap _ _).symm
    _ = _ := congrArg (fun I : Ideal NewtonAmbientRing => I.comap e.toRingHom) hI

#print axioms witnessCorrectedPolynomial_equation
#print axioms witnessAffineCenter_map

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
