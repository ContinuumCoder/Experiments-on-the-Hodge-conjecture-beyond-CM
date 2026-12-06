import MumfordUpstream.NativePolynomialCoordinates
import MumfordUpstream.RealLocalDiffeomorph
import MumfordUpstream.RelativeSNCAnalyticSpan
import OAI.AlgebraicGeometry.Cycles.Functoriality.IntrinsicEtale

/-! A pointed algebraic étale chart gives the required native real coordinate span. -/

namespace MumfordUpstream.RelativeBoundaryCoordinates

open AlgebraicGeometry CategoryTheory Set Filter
open OAI.AlgebraicGeometry.Comparison.Betti.RegularSmoothness
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Cycles.Functoriality.IntrinsicEtale.Construction
open scoped Manifold ContDiff Topology

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {X T : Over complexBase} [IsIntegral X.left] [Smooth X.hom]
  [IsIntegral T.left] [IsAffine T.left] [IsSeparated X.hom]
  {τ : Type} [Fintype τ]

/-- For an affine integral source, the morphisms of the algebraic
comparison chart act by local diffeomorphisms. -/
theorem nativeEtaleCoordinateSpan_localDiffeomorph (a : T ⟶ X) (b : T ⟶ nativePolynomialSpace (τ ⊕ Unit))
    [Etale a.left] [Etale b.left] (z : schemeComplexPoints T) :
    letI : Smooth T.hom := a.w ▸ (inferInstance : Smooth (a.left ≫ X.hom))
    IsLocalDiffeomorphAt 𝓘(ℝ,NativeModel T) 𝓘(ℝ,NativeModel X) ∞ (schemeComplexPoints.map a) z ∧
    IsLocalDiffeomorphAt 𝓘(ℝ,NativeModel T) 𝓘(ℝ,τ ⊕ Unit → ℂ) ∞
      (nativePolynomialCoordinates (τ ⊕ Unit) ∘ schemeComplexPoints.map b) z := by
  letI : Smooth T.hom := a.w ▸ (inferInstance : Smooth (a.left ≫ X.hom))
  have hAa : IsAffineHom a.left := by
    let : IsAffineHom (a.left ≫ X.hom) := a.w.symm ▸ (inferInstance : IsAffineHom T.hom)
    exact IsAffineHom.of_comp a.left X.hom
  let : IsAffineHom a.left := hAa
  let : IsAffine (nativePolynomialSpace (τ ⊕ Unit)).left :=
    inferInstanceAs (IsAffine (Spec (.of (MvPolynomial (τ ⊕ Unit) ℂ))))
  have hAb : IsAffineHom b.left := isAffineHom_of_isAffine b.left
  let : IsAffineHom b.left := hAb
  refine ⟨isLocalDiffeomorphAt_real_of_holomorphic (isLocalDiffeomorph_nativeScheme_affineEtale a z),?_⟩
  have hn := nativePolynomialCoordinates_isLocalDiffeomorph (τ ⊕ Unit) (schemeComplexPoints.map b z)
  have hb := isLocalDiffeomorph_nativeScheme_affineEtale b z
  exact isLocalDiffeomorphAt_real_of_holomorphic (IsLocalDiffeomorphAt.comp _ _ hb hn)

#print axioms nativeEtaleCoordinateSpan_localDiffeomorph

end
end MumfordUpstream.RelativeBoundaryCoordinates
