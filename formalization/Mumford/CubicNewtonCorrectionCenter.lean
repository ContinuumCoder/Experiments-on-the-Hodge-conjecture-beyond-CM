import Mumford.CubicToricAmpleCenter
import Mumford.CubicFiniteJetCenterTransport
import Mumford.CubicFrameNormalForm

/-! The quadratic correction used in the Newton normal form
transports the exact Rees center on a neighborhood of the origin. -/

namespace Mumford.Cubic.Toric

open Mumford.Cubic Mumford.CubicPlaneConfiguration MvPolynomial

noncomputable section
set_option maxHeartbeats 5600000
set_option maxRecDepth 10000

abbrev branchNewtonIndex : Fin 4 → Fin 5 := variableIndex ∘ branchToNewton

def newtonCorrectionVector (D : Fin 4 → BranchPolynomial ℂ) : Fin 5 → NewtonAmbientRing :=
  ![0,rename branchNewtonIndex (D 0),rename branchNewtonIndex (D 1),
    rename branchNewtonIndex (D 2),rename branchNewtonIndex (D 3)]

abbrev newtonCorrection (D : Fin 4 → BranchPolynomial ℂ) : NewtonAmbientRing →ₐ[ℂ] NewtonAmbientRing :=
  quadraticSubstitution (newtonCorrectionVector D)

theorem newtonCorrection_apply_z (D : Fin 4 → BranchPolynomial ℂ) :
    newtonCorrection D (X (variableIndex .z)) = X (variableIndex .z) := by
  simp [quadraticSubstitution,newtonCorrectionVector,variableIndex]

theorem newtonCorrection_rename_branch (D : Fin 4 → BranchPolynomial ℂ) (F : BranchPolynomial ℂ) :
    newtonCorrection D (rename branchNewtonIndex F) = rename branchNewtonIndex (branchCorrection D F) := by
  have h : (newtonCorrection D).comp (rename branchNewtonIndex) =
      (rename branchNewtonIndex).comp (branchCorrection D) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [quadraticSubstitution,newtonCorrectionVector,branchCorrection,
      branchNewtonIndex,branchToNewton,variableIndex]
  exact DFunLike.congr_fun h F

theorem newtonCorrection_apply_equation (D : Fin 4 → BranchPolynomial ℂ) (F : BranchPolynomial ℂ) :
    newtonCorrection D (X (variableIndex .z)^2 + rename branchNewtonIndex F) =
      X (variableIndex .z)^2 + rename branchNewtonIndex (branchCorrection D F) := by
  rw [map_add,map_pow,newtonCorrection_apply_z,newtonCorrection_rename_branch]

theorem newtonCorrectionVector_quadratic (D : Fin 4 → BranchPolynomial ℂ)
    (hD : ∀ i, (D i).IsHomogeneous 2) (i : Fin 5) :
    newtonCorrectionVector D i ∈ newtonOriginIdeal^2 := by
  have h (b : Fin 4) : rename branchNewtonIndex (D b) ∈ newtonOriginIdeal^2 := by
    apply (mem_pow_idealOfVars_iff 2 _).mpr
    intro d hd
    have hHomogeneous := (hD b).rename_isHomogeneous (f := branchNewtonIndex)
    by_contra! hd'
    exact (MvPolynomial.mem_support_iff.mp hd) (hHomogeneous.coeff_eq_zero (by omega))
  fin_cases i <;> simp [newtonCorrectionVector,h]

def correctedOriginCenter (D : Fin 4 → BranchPolynomial ℂ) : Ideal NewtonAmbientRing :=
  ampleMonomialIdeal.comap (newtonCorrection D).toRingHom

theorem correctedOriginCenter_bounds (D : Fin 4 → BranchPolynomial ℂ)
    (hD : ∀ i, (D i).IsHomogeneous 2) :
    newtonOriginIdeal^90 ≤ correctedOriginCenter D ∧ correctedOriginCenter D ≤ newtonOriginIdeal :=
  tangentCenter_bounds newtonOriginIdeal ampleMonomialIdeal (newtonCorrection D).toRingHom
    (quadraticSubstitution_sub_mem _ (newtonCorrectionVector_quadratic D hD)) 90
    originIdeal_pow_le_ampleMonomialIdeal ampleMonomialIdeal_le_origin

theorem correctedOriginCenter_localized (D : Fin 4 → BranchPolynomial ℂ)
    (hD : ∀ i, (D i).IsHomogeneous 2) :
    ∃ d : NewtonAmbientRing, d - 1 ∈ newtonOriginIdeal ∧
      (correctedOriginCenter D).map ((algebraMap NewtonAmbientRing (Localization.Away d)).comp
        (newtonCorrection D).toRingHom) =
        ampleMonomialIdeal.map (algebraMap NewtonAmbientRing (Localization.Away d)) :=
  tangentCenter_localized newtonOriginIdeal ampleMonomialIdeal (newtonCorrection D).toRingHom
    (quadraticSubstitution_sub_mem _ (newtonCorrectionVector_quadratic D hD))
    (idealOfVars_fg _ _) 90 originIdeal_pow_le_ampleMonomialIdeal

#print axioms newtonCorrection_apply_equation
#print axioms correctedOriginCenter_localized

end
end Mumford.Cubic.Toric
