import MumfordUpstream.AlgebraicConormalKernelChangeEquation

/-! The square of the dual Cartier frame cancels the squared change
of equation in actual sections of the conormal presheaf kernel. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite KaehlerDifferential
open Mumford.Cubic
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {A : Type} [CommRing A]

/-- The dual functional to the given regular generator of the ideal. -/
def principalIdealDualFrame (I : Ideal A) (t : A)
    (hI : I = Ideal.span {t}) (ht : IsRegular t) : I →ₗ[A] A :=
  (principalIdealFrame I t hI ht).symm.toLinearMap

theorem principalIdealDualFrame_changeEquation (I : Ideal A) (t : A) (u : Aˣ)
    (hI : I = Ideal.span {t}) (ht : IsRegular t)
    (hI' : I = Ideal.span {(u : A) * t}) (ht' : IsRegular ((u : A) * t)) :
    principalIdealDualFrame I ((u : A) * t) hI' ht' =
      (u⁻¹ : Aˣ).val • principalIdealDualFrame I t hI ht := by
  apply LinearMap.ext
  intro x
  let e := principalIdealFrame I t hI ht
  let e' := principalIdealFrame I ((u : A) * t) hI' ht'
  apply e'.injective
  change e' (e'.symm x) = e' ((u⁻¹ : Aˣ).val • e.symm x)
  rw [LinearEquiv.apply_symm_apply]
  have hFrame (r : A) : e' r = e ((u : A) • r) := by
    apply Subtype.ext
    change r * ((u : A) * t) = ((u : A) * r) * t
    ring
  rw [hFrame, smul_smul, Units.mul_inv, one_smul, LinearEquiv.apply_symm_apply]

variable (Z : Over complexBase) {E : Scheme} (c : E ⟶ Z.left)

local instance logPoleFrameSectionComplex (U : Z.left.Opensᵒᵖ) :
    Algebra ℂ (sectionRing Z U) := specSectionScalarAlgebra Z.hom U.unop

private abbrev K (q : ℕ) (U : Z.left.Opensᵒᵖ) := conormalKernelAt Z c q U
private abbrev L (U : Z.left.Opensᵒᵖ) := conormalIdeal Z c U →ₗ[sectionRing Z U] sectionRing Z U

/-- Before sheafification the intrinsic form is an element of the
conormal kernel twisted by the square of the dual Cartier line. -/
def logNumeratorTwistedConormalTensor (q : ℕ) (U : Z.left.Opensᵒᵖ) (t : sectionRing Z U)
    (hI : conormalIdeal Z c U = Ideal.span {t}) (ht : IsRegular t)
    (w : logNumeratorLattice (K := ℂ) q t) :
    K Z c q U ⊗[sectionRing Z U] (L Z c U ⊗[sectionRing Z U] L Z c U) :=
  let v := principalIdealDualFrame (conormalIdeal Z c U) t hI ht
  (conormalKernelSectionEquiv Z c q U t hI ht w) ⊗ₜ[sectionRing Z U]
    (v ⊗ₜ[sectionRing Z U] v)

/-- Multiplying the numerator and equation by the same unit leaves
the intrinsic double-pole-twisted section unchanged. -/
theorem logNumeratorTwistedConormalTensor_changeEquation (q : ℕ) (U : Z.left.Opensᵒᵖ)
    (t : sectionRing Z U) (u : (sectionRing Z U)ˣ)
    (hI : conormalIdeal Z c U = Ideal.span {t}) (ht : IsRegular t)
    (hI' : conormalIdeal Z c U = Ideal.span {(u : sectionRing Z U) * t})
    (ht' : IsRegular ((u : sectionRing Z U) * t))
    (w : logNumeratorLattice (K := ℂ) q t) :
    logNumeratorTwistedConormalTensor Z c q U ((u : sectionRing Z U) * t) hI' ht'
      (changeNumeratorEquation q t u w) =
    logNumeratorTwistedConormalTensor Z c q U t hI ht w := by
  unfold logNumeratorTwistedConormalTensor
  dsimp only
  rw [conormalKernelSectionEquiv_changeEquation Z c q U t u hI ht hI' ht' w,
    principalIdealDualFrame_changeEquation (conormalIdeal Z c U) t u hI ht hI' ht']
  simp only [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul]
  have h : ((u⁻¹ : (sectionRing Z U)ˣ).val *
      (u⁻¹ : (sectionRing Z U)ˣ).val) * (u : sectionRing Z U)^2 = 1 := by
    rw [← pow_two, ← mul_pow, Units.inv_mul, one_pow]
  rw [h, one_smul]

#print axioms principalIdealDualFrame_changeEquation
#print axioms logNumeratorTwistedConormalTensor_changeEquation

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
