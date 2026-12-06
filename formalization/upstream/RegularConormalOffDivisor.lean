import MumfordUpstream.AlgebraicCartierRegularLogInclusion
import MumfordUpstream.ModuleSheafificationOpenRestriction

/-! The regular numerator map is invertible on every open where the
conormal ideal is the unit ideal. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory Limits Opposite
open Mumford.Cubic
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SpecScalarTransport
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable (Z : Over complexBase) {E : Scheme.{0}} (c : E ⟶ Z.left)

local instance regularConormalSectionComplex (U : Z.left.Opensᵒᵖ) : Algebra ℂ (sectionRing Z U) :=
  specSectionScalarAlgebra Z.hom U.unop

/-- In the unit frame, the canonical regular numerator map identifies
the exterior coefficients with the full conormal kernel. -/
theorem regularToConormalKernel_app_isIso (q : ℕ) (U : Z.left.Opensᵒᵖ)
    (hU : conormalIdeal Z c U = ⊤) : IsIso ((regularToConormalKernel Z c q).app U) := by
  let A := sectionRing Z U
  let I := conormalIdeal Z c U
  let t : A := 1
  have hI : I = Ideal.span {t} := hU.trans Ideal.span_singleton_one.symm
  have ht : IsRegular t := isRegular_one
  let a := chosenPrincipalGenerator I t hI
  let F := exteriorForms Z q U
  let e₁ := principalConormalTensorFrame I q t hI ht
  let e₂ : (I ⊗[A] F) ≃ₗ[A] I ⊗[A] (I ⊗[A] F) :=
    (TensorProduct.lid A (I ⊗[A] F)).symm.trans
      (TensorProduct.congr (principalIdealFrame I t hI ht) (LinearEquiv.refl _ _))
  let e : F ≃ₗ[A] I ⊗[A] (I ⊗[A] F) := e₁.trans e₂
  have he₂ (v : I ⊗[A] F) : e₂ v = a ⊗ₜ[A] v := by
    change TensorProduct.congr (principalIdealFrame I t hI ht) (LinearEquiv.refl A _)
      ((TensorProduct.lid A (I ⊗[A] F)).symm v) = _
    rw [TensorProduct.lid_symm_apply, TensorProduct.congr_tmul]
    have ha : principalIdealFrame I t hI ht 1 = a := by
      apply Subtype.ext
      exact one_mul t
    rw [ha, LinearEquiv.refl_apply]
  have he (w : F) : e w = a ⊗ₜ[A] (a ⊗ₜ[A] w) := by
    change e₂ (principalConormalTensorFrame I q t hI ht w) = _
    rw [he₂, principalConormalTensorFrame_apply]
  have hs : Function.Bijective (regularLogNumerator q t) := by
    have h (w : F) : (regularLogNumerator q t w).val = w := one_smul A w
    constructor
    · intro x y hxy
      exact (h x).symm.trans ((congrArg Subtype.val hxy).trans (h y))
    · intro z
      exact ⟨z.val, Subtype.ext (h z.val)⟩
  let k := conormalKernelSectionEquiv Z c q U t hI ht
  have hmap (w : F) : (regularToConormalKernel Z c q).app U (e w) =
      k (regularLogNumerator q t w) := by
    rw [he]
    exact regularToConormalKernel_principal Z c q U t hI ht w
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have hbij : Function.Bijective (fun w : F => (regularToConormalKernel Z c q).app U (e w)) :=
    (show (fun w : F => (regularToConormalKernel Z c q).app U (e w)) =
      fun w : F => k (regularLogNumerator q t w) from funext hmap) ▸
        k.bijective.comp hs
  constructor
  · intro x y hxy
    have h' : e (e.symm x) = e (e.symm y) := congrArg e <|
      hbij.injective (by simpa only [e.apply_symm_apply] using hxy)
    simpa only [e.apply_symm_apply] using h'
  · intro y
    obtain ⟨w, hw⟩ := hbij.surjective y
    exact ⟨e w, hw⟩

variable {Y : Scheme.{0}} (f : Y ⟶ Z.left) [IsOpenImmersion f]

/-- The unit-ideal calculation survives restriction and sheafification,
on the actual native comparison map. -/
theorem restrictedRegularConormal_isIso (q : ℕ)
    (h : ∀ U : Y.Opens, conormalIdeal Z c (op (f ''ᵁ U)) = ⊤) :
    IsIso ((openPresheafModulesRestrict f).map (regularToConormalKernel Z c q)) := by
  let G := openPresheafModulesRestrict f
  let r := regularToConormalKernel Z c q
  have (U : Y.Opensᵒᵖ) : IsIso ((G.map r).app U) := by
    have hIso := regularToConormalKernel_app_isIso Z c q (op (f ''ᵁ U.unop)) (h U.unop)
    rw [ConcreteCategory.isIso_iff_bijective] at hIso ⊢
    exact hIso
  let e := PresheafOfModules.isoMk (fun U => asIso ((G.map r).app U)) (by
    intro U V i
    exact (G.map r).naturality i)
  exact e.isIso_hom

#print axioms regularToConormalKernel_app_isIso
#print axioms restrictedRegularConormal_isIso

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
