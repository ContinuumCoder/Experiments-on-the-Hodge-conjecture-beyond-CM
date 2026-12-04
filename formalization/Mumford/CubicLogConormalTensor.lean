import Mumford.CubicIdealQuotientLogWedge

/-! A regular principal frame identifies the tensor conormal kernel
with the native logarithmic numerator module. -/

namespace Mumford.Cubic

open KaehlerDifferential
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {A : Type} [CommRing A] [Algebra ℂ A]

def chosenPrincipalGenerator (I : Ideal A) (t : A) (hI : I = Ideal.span {t}) : I :=
  ⟨t, hI.symm ▸ Ideal.subset_span (Set.mem_singleton t)⟩

def principalIdealFrame (I : Ideal A) (t : A) (hI : I = Ideal.span {t}) (ht : IsRegular t) : A ≃ₗ[A] I :=
  LinearEquiv.ofBijective ((LinearMap.id : A →ₗ[A] A).smulRight (chosenPrincipalGenerator I t hI)) (by
    constructor
    · intro x y h
      exact ht.right (congrArg Subtype.val h)
    · intro w
      have hw : w.val ∈ Ideal.span {t} := hI ▸ w.property
      obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp hw
      exact ⟨a, Subtype.ext ha⟩)

def principalConormalTensorFrame (I : Ideal A) (q : ℕ) (t : A) (hI : I = Ideal.span {t})
    (ht : IsRegular t) : (⋀[A]^q Ω[A⁄ℂ]) ≃ₗ[A] I ⊗[A] (⋀[A]^q Ω[A⁄ℂ]) :=
  (TensorProduct.lid A (⋀[A]^q Ω[A⁄ℂ])).symm.trans
    (TensorProduct.congr (principalIdealFrame I t hI ht) (LinearEquiv.refl _ _))

theorem principalConormalTensorFrame_apply (I : Ideal A) (q : ℕ) (t : A) (hI : I = Ideal.span {t})
    (ht : IsRegular t) (w : ⋀[A]^q Ω[A⁄ℂ]) :
    principalConormalTensorFrame I q t hI ht w = chosenPrincipalGenerator I t hI ⊗ₜ[A] w := by
  simp only [principalConormalTensorFrame, LinearEquiv.trans_apply, TensorProduct.lid_symm_apply,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply]
  congr 1
  exact Subtype.ext (one_mul t)

theorem principalConormalTensorFrame_kernel_iff (I : Ideal A) (q : ℕ) (t : A) (hI : I = Ideal.span {t})
    (ht : IsRegular t) (w : ⋀[A]^q Ω[A⁄ℂ]) :
    principalConormalTensorFrame I q t hI ht w ∈
      LinearMap.ker (TensorProduct.lift (idealQuotientLogWedge (K := ℂ) I q)) ↔
      w ∈ logNumeratorLattice (K := ℂ) q t := by
  rw [LinearMap.mem_ker, principalConormalTensorFrame_apply, TensorProduct.lift.tmul,
    ← simplePoleDerivativeObstruction_ker, LinearMap.mem_ker]
  let e := Submodule.quotEquivOfEq _ _ ((congrArg (fun J : Ideal A => idealFormSubmodule ℂ J (q+1)) hI).trans
    (idealFormSubmodule_principal (K := ℂ) (q+1) t))
  have h : e (idealQuotientLogWedge I q (chosenPrincipalGenerator I t hI) w) =
      simplePoleDerivativeObstruction q t w :=
    idealQuotientLogWedge_of_principal I q t hI _ rfl w
  constructor
  · intro hw
    rw [← h, hw, map_zero]
  · intro hw
    exact e.injective (h.trans (hw.trans (map_zero e).symm))

def principalConormalTensorKernelEquiv (I : Ideal A) (q : ℕ) (t : A) (hI : I = Ideal.span {t})
    (ht : IsRegular t) : logNumeratorLattice (K := ℂ) q t ≃ₗ[A]
      LinearMap.ker (TensorProduct.lift (idealQuotientLogWedge (K := ℂ) I q)) :=
  (principalConormalTensorFrame I q t hI ht).ofSubmodules _ _ (by
    ext x
    rw [Submodule.mem_map_equiv]
    simpa only [LinearEquiv.apply_symm_apply] using
      (principalConormalTensorFrame_kernel_iff I q t hI ht
        ((principalConormalTensorFrame I q t hI ht).symm x)).symm)

#print axioms principalConormalTensorKernelEquiv

end
end Mumford.Cubic
