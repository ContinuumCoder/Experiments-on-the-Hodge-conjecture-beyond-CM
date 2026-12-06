import Mumford.AffineConicPointInterpolation
import MumfordUpstream.RationalCurveFromParameterOpen
import MumfordUpstream.GaussianPrincipalParameterPoints

/-! A smooth projective model of a marked affine conic over affine
space inherits the explicit curves interpolating the marked points. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory Set
open Mumford Mumford.QuadraticCover
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open MumfordUpstream.CyclicPeriodCompactCurve
open MumfordUpstream.GaussianWeierstrassGraphComparison
open scoped Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

private abbrev P := compactPeriodParameterLine

def affineLocalizedParameter (d : ℂ[X]) (u : Localization.Away d) :
    affineSchemeOver ℂ (Localization.Away u) ⟶ P :=
  affineAlgHomOverSpecEquiv ℂ (Localization.Away d) (Localization.Away u)
    (Algebra.algHom ℂ _ _) ≫ gaussianPrincipalParameterOpenOver d

instance (d : ℂ[X]) (u : Localization.Away d) :
    IsOpenImmersion (affineLocalizedParameter d u).left := by
  unfold affineLocalizedParameter
  rw [Over.comp_left,affineAlgHomOverSpecEquiv_left]
  let : IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (Algebra.algHom ℂ (Localization.Away d) (Localization.Away u)).toRingHom)) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := .of (Localization.Away d)) u
  infer_instance

theorem affineLocalizedParameter_at (d : ℂ[X]) (u : Localization.Away d)
    (e : Localization.Away u →ₐ[ℂ] ℂ) (t : ℂ)
    (ht : ∀ f : ℂ[X], e (algebraMap (Localization.Away d) _
      (algebraMap ℂ[X] _ f)) = f.eval t) :
    affineSchemePointEquiv (Localization.Away u) e ≫ affineLocalizedParameter d u = finiteParameterPoint t := by
  unfold affineLocalizedParameter gaussianPrincipalParameterOpenOver finiteParameterPoint
  simp only [← Category.assoc,← affineSchemePointEquiv_comap]
  congr 2
  apply AlgHom.ext
  intro f
  exact ht f

/-- Compose an affine morphism with any proper target and extend the
interpolating open curve to the projective line. -/
theorem exists_rationalCurve_of_affineConicCharacters {ι : Type}
    (a b c : MvPolynomial ι ℂ) (m : MvPolynomial (Option ι) ℂ)
    {Y : Over (Spec (.of ℂ))} [IsProper Y.hom]
    (k : affineSchemeOver ℂ (LocalizedRootAlgebra (affineConicRadicand a b c) m) ⟶ Y)
    (χ₀ χ₁ : LocalizedRootAlgebra (affineConicRadicand a b c) m →ₐ[ℂ] ℂ)
    (h₀ : let z := affineConicParameters χ₀
      (MvPolynomial.eval z b)^2 - 4 * MvPolynomial.eval z a * MvPolynomial.eval z c ≠ 0)
    (h₁ : let z := affineConicParameters χ₁
      (MvPolynomial.eval z b)^2 - 4 * MvPolynomial.eval z a * MvPolynomial.eval z c ≠ 0) :
    ∃ g : P ⟶ Y, finiteParameterPoint 0 ≫ g = affineSchemePointEquiv _ χ₀ ≫ k ∧
      reciprocalParameterPoint 0 ≫ g = affineSchemePointEquiv _ χ₁ ≫ k := by
  obtain ⟨d,u,F,e₀,e₁,h₀',h₁',hd₀,hd₁,_⟩ :=
    exists_interpolate_affineConicCharacters a b c m χ₀ χ₁ h₀ h₁
  let L := LocalizedRootAlgebra (affineConicRadicand a b c) m
  let T := Localization.Away u
  let j := affineLocalizedParameter d u
  let m' := affineAlgHomOverSpecEquiv ℂ L T F
  let x := affineSchemePointEquiv T e₀
  let y := affineSchemePointEquiv T e₁
  obtain ⟨g,hg₀,hg₁⟩ := exists_markedRationalCurve_of_parameterOpen j (m' ≫ k) x y 0 1
    (affineLocalizedParameter_at d u e₀ 0 hd₀) (affineLocalizedParameter_at d u e₁ 1 hd₁)
  refine ⟨g,hg₀.trans ?_,hg₁.trans ?_⟩
  · change affineSchemePointEquiv T e₀ ≫ _ ≫ k = _
    rw [← Category.assoc,← affineSchemePointEquiv_comap]
    exact congrArg (fun e => affineSchemePointEquiv L e ≫ k) h₀'
  · change affineSchemePointEquiv T e₁ ≫ _ ≫ k = _
    rw [← Category.assoc,← affineSchemePointEquiv_comap]
    exact congrArg (fun e => affineSchemePointEquiv L e ≫ k) h₁'

#print axioms exists_rationalCurve_of_affineConicCharacters

end
end Mumford.Betti
