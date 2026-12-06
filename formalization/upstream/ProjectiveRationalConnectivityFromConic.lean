import MumfordUpstream.AffineConicRationalCurves
import MumfordUpstream.ComplexPointDominantOpen

/-! A dominant map from a marked affine conic transports the
interpolating curves to a smooth projective target. -/

namespace Mumford.Betti

open Mumford Mumford.QuadraticCover
open AlgebraicGeometry CategoryTheory Set
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem rationallyConnected_of_dominantAffineConic {ι : Type}
    (a b c : MvPolynomial ι ℂ) (m : MvPolynomial (Option ι) ℂ) (Y : Variety)
    (f : affineSchemeOver ℂ (LocalizedRootAlgebra (affineConicRadicand a b c) m) ⟶ Y.toOver)
    [IsDominant f.left] [LocallyOfFinitePresentation f.left] [QuasiCompact f.left]
    (h : ∀ χ : LocalizedRootAlgebra (affineConicRadicand a b c) m →ₐ[ℂ] ℂ,
      let z := affineConicParameters χ
      (MvPolynomial.eval z b)^2 - 4 * MvPolynomial.eval z a * MvPolynomial.eval z c ≠ 0) :
    RationallyConnected Y := by
  let : IsProper Y.toOver.hom := Y.presentation.isProper
  let : IsIntegral Y.toOver.left := Y.property
  let : CompactSpace Y.toOver.left := QuasiCompact.compactSpace_of_compactSpace Y.toOver.hom
  let : Y.toOver.left.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from Y.toOver.hom]
    infer_instance
  obtain ⟨U,hU,hIm⟩ := exists_open_of_dominant_surjectiveOnComplexPoints f
  refine ⟨U,hU,fun x y hx hy => ?_⟩
  obtain ⟨u,hu⟩ := hIm x hx
  obtain ⟨v,hv⟩ := hIm y hy
  obtain ⟨χ,rfl⟩ := (affineSchemePointEquiv _).surjective u
  obtain ⟨ψ,rfl⟩ := (affineSchemePointEquiv _).surjective v
  obtain ⟨g,hg₀,hg₁⟩ := exists_rationalCurve_of_affineConicCharacters a b c m f χ ψ (h χ) (h ψ)
  exact ⟨g,hg₀.trans hu,hg₁.trans hv⟩

#print axioms rationallyConnected_of_dominantAffineConic

end
end Mumford.Betti
