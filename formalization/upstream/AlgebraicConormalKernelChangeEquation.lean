import MumfordUpstream.AlgebraicConormalKernelRestriction
import Mumford.CubicLogDifferentialRestriction

/-! The untwisted conormal kernel has the expected squared Cartier
transition factor. The native numerator itself has a single factor. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite
open Mumford.Cubic
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (Z : Over complexBase) {E : Scheme} (c : E ⟶ Z.left)

local instance (U : Z.left.Opensᵒᵖ) : Algebra ℂ (sectionRing Z U) :=
  specSectionScalarAlgebra Z.hom U.unop

theorem conormalKernelSectionEquiv_changeEquation (q : ℕ) (U : Z.left.Opensᵒᵖ)
    (t : sectionRing Z U) (u : (sectionRing Z U)ˣ)
    (hI : conormalIdeal Z c U = Ideal.span {t}) (ht : IsRegular t)
    (hI' : conormalIdeal Z c U = Ideal.span {(u : sectionRing Z U)*t})
    (ht' : IsRegular ((u : sectionRing Z U)*t)) (w : logNumeratorLattice (K := ℂ) q t) :
    conormalKernelSectionEquiv Z c q U ((u : sectionRing Z U)*t) hI' ht' (changeNumeratorEquation q t u w) =
      (u : sectionRing Z U)^2 • conormalKernelSectionEquiv Z c q U t hI ht w := by
  let R := sectionRing Z U
  let a := chosenPrincipalGenerator (conormalIdeal Z c U) t hI
  let a' := chosenPrincipalGenerator (conormalIdeal Z c U) ((u : R)*t) hI'
  have hA : a' = (u : R) • a := Subtype.ext rfl
  apply conormalPresheafKernel_inclusion_injective Z c q U
  rw [map_smul, conormalKernelSectionEquiv_inclusion, conormalKernelSectionEquiv_inclusion,
    principalConormalTensorFrame_apply, principalConormalTensorFrame_apply]
  change a' ⊗ₜ[R] ((u : R) • w.val) = (u : R)^2 • (a ⊗ₜ[R] w.val)
  rw [hA, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, pow_two]

#print axioms conormalKernelSectionEquiv_changeEquation

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
