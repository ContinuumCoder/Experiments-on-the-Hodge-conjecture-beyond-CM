import MumfordUpstream.RelativeBettiCoefficientExtension
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! A positive rational normal class has the same restriction and
remains nonzero under extension to complex Betti cohomology. -/

namespace MumfordUpstream.RelativeBettiCoefficientExtension

open CategoryTheory
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open scoped TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev C := ModuleCat.of ℂ ℂ

def complexifyRelativeBettiClass {X : TopCat.{0}} {U : Set X} {n : ℕ}
    (x : relativeSingularCohomology Q X U n) :
    relativeSingularCohomology C X U n :=
  relativeCohomologyCoefficientMap ℂ X U n ((1 : ℂ) ⊗ₜ[ℚ] x)

theorem complexifyRelativeBettiClass_injective (X : TopCat.{0}) (U : Set X) (n : ℕ) :
    Function.Injective (complexifyRelativeBettiClass (X := X) (U := U) (n := n)) := by
  let V := relativeSingularCohomology Q X U n
  let i := Algebra.linearMap ℚ ℂ
  have hi : LinearMap.ker i = ⊥ := LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective
  obtain ⟨s,hs⟩ := LinearMap.exists_leftInverse_of_injective i hi
  have h₁ : s (1 : ℂ) = 1 := by
    have h := LinearMap.congr_fun hs 1
    change s (algebraMap ℚ ℂ 1) = 1 at h
    simpa only [map_one] using h
  let r := (TensorProduct.lid ℚ V).toLinearMap.comp (TensorProduct.map s LinearMap.id)
  have hr (v : V) : r ((1 : ℂ) ⊗ₜ[ℚ] v) = v := by
    change (TensorProduct.lid ℚ V) (TensorProduct.map s LinearMap.id ((1 : ℂ) ⊗ₜ[ℚ] v)) = _
    rw [TensorProduct.map_tmul, h₁, LinearMap.id_apply, TensorProduct.lid_tmul, one_smul]
  intro a b h
  have he := relativeCohomologyCoefficientMap_injective ℂ X U n h
  exact (hr a).symm.trans ((congrArg r he).trans (hr b))

theorem complexifyRelativeBettiClass_naturality {X Y : TopCat.{0}}
    {U : Set X} {V : Set Y} (f : X ⟶ Y) (hf : Set.MapsTo f U V) (n : ℕ)
    (x : relativeSingularCohomology Q Y V n) :
    relativeSingularCohomologyMap C f hf n (complexifyRelativeBettiClass x) =
      complexifyRelativeBettiClass (relativeSingularCohomologyMap Q f hf n x) := by
  change relativeSingularCohomologyMap C f hf n
      (relativeCohomologyCoefficientMap ℂ Y V n ((1 : ℂ) ⊗ₜ[ℚ] x)) =
    relativeCohomologyCoefficientMap ℂ X U n ((1 : ℂ) ⊗ₜ[ℚ] relativeSingularCohomologyMap Q f hf n x)
  rw [relativeCohomologyCoefficientMap_naturality, LinearMap.baseChange_tmul]

#print axioms complexifyRelativeBettiClass_injective
#print axioms complexifyRelativeBettiClass_naturality

end
end MumfordUpstream.RelativeBettiCoefficientExtension
