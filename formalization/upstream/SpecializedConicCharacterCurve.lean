import Mumford.SpecializationLift
import MumfordUpstream.AffineConicRationalCurves
import MumfordUpstream.MarkedRationalCurveCommonOpen

/-! Interpolation with one base coordinate held constant. -/

namespace Mumford.Betti

open Mumford Mumford.PolynomialParameter Mumford.QuadraticCover
open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open MumfordUpstream.CyclicPeriodCompactCurve
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

private abbrev CS := Over (Spec (.of ℂ))

abbrev affineConicParameter {ι : Type} (a b c : MvPolynomial ι ℂ)
    (m : MvPolynomial (Option ι) ℂ) (i : ι) : LocalizedRootAlgebra (affineConicRadicand a b c) m :=
  algebraMap (MvPolynomial (Option ι) ℂ) _ (MvPolynomial.X (some i))

abbrev SpecializedConicRing {ι : Type} (a b c : MvPolynomial ι ℂ)
    (m : MvPolynomial (Option ι) ℂ) (i : ι) (s : ℂ) :=
  FibreRing (affineConicParameter a b c m i) s

theorem exists_affineCurve_in_specializedConic {ι : Type} (a b c : MvPolynomial ι ℂ)
    (m : MvPolynomial (Option ι) ℂ) (i : ι) (s : ℂ)
    (χ₀ χ₁ : SpecializedConicRing a b c m i s →ₐ[ℂ] ℂ)
    (hSmooth : ∀ χ : LocalizedRootAlgebra (affineConicRadicand a b c) m →ₐ[ℂ] ℂ,
      let z := affineConicParameters χ
      (MvPolynomial.eval z b)^2 - 4 * MvPolynomial.eval z a * MvPolynomial.eval z c ≠ 0) :
    ∃ (U : CS) (j : U ⟶ compactPeriodParameterLine), IsOpenImmersion j.left ∧
      ∃ (f : U ⟶ affineSchemeOver ℂ (SpecializedConicRing a b c m i s)) (x y : schemeComplexPoints U),
        x ≫ j = finiteParameterPoint 0 ∧ y ≫ j = finiteParameterPoint 1 ∧
        x ≫ f = affineSchemePointEquiv _ χ₀ ∧ y ≫ f = affineSchemePointEquiv _ χ₁ := by
  let η := affineConicParameter a b c m i
  let q := specialization η s
  let Φ₀ := χ₀.comp q
  let Φ₁ := χ₁.comp q
  have h₀ : Φ₀ η = s := by
    change χ₀ (specialization η s η) = s
    rw [specialization_parameter,χ₀.commutes]
    rfl
  have h₁ : Φ₁ η = s := by
    change χ₁ (specialization η s η) = s
    rw [specialization_parameter,χ₁.commutes]
    rfl
  obtain ⟨d,u,F,e₀,e₁,he₀,he₁,hd₀,hd₁,hConst⟩ :=
    exists_interpolate_affineConicCharacters a b c m Φ₀ Φ₁ (hSmooth Φ₀) (hSmooth Φ₁)
  let R := Localization.Away u
  let T := SpecializedConicRing a b c m i s
  have hF : F η = algebraMap ℂ R s := by
    have h := hConst i (h₀.trans h₁.symm)
    change F η = algebraMap ℂ R (Φ₀ η) at h
    rwa [h₀] at h
  let G : T →ₐ[ℂ] R := specializationLift η s F hF
  have hG₀ : e₀.comp G = χ₀ := by
    apply AlgHom.ext
    intro z
    obtain ⟨r,rfl⟩ := specialization_surj η s z
    change e₀ (G (specialization η s r)) = Φ₀ r
    rw [specializationLift_apply]
    exact DFunLike.congr_fun he₀ r
  have hG₁ : e₁.comp G = χ₁ := by
    apply AlgHom.ext
    intro z
    obtain ⟨r,rfl⟩ := specialization_surj η s z
    change e₁ (G (specialization η s r)) = Φ₁ r
    rw [specializationLift_apply]
    exact DFunLike.congr_fun he₁ r
  let f := affineAlgHomOverSpecEquiv ℂ T R G
  refine ⟨_,affineLocalizedParameter d u,inferInstance,f,affineSchemePointEquiv R e₀,
    affineSchemePointEquiv R e₁,affineLocalizedParameter_at d u e₀ 0 hd₀,
    affineLocalizedParameter_at d u e₁ 1 hd₁,?_,?_⟩
  · rw [← affineSchemePointEquiv_comap]
    exact congrArg (affineSchemePointEquiv T) hG₀
  · rw [← affineSchemePointEquiv_comap]
    exact congrArg (affineSchemePointEquiv T) hG₁

#print axioms exists_affineCurve_in_specializedConic

end
end Mumford.Betti
