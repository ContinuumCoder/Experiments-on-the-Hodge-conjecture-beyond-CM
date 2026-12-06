import OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
import OAI.AlgebraicGeometry.HilbertScheme.Presentations.Has
import OAI.AlgebraicGeometry.HilbertScheme.Presentations.Relative.ProjectiveBaseChange

/-! A relative Hilbert projective presentation over the complex point
gives an absolute projective embedding over that same point. -/

namespace Mumford.Betti

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.HilbertScheme.Presentations

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev S := ProjectiveSpace.complexBase

private theorem complexProjectiveSpace_map (n : ℕ) :
    Has.Core.projectiveSpaceMap ℂ n = ProjectiveSpace.projectiveSpaceToBase n := by
  unfold Has.Core.projectiveSpaceMap ProjectiveSpace.projectiveSpaceToBase
  congr 1

private def relativeToAbsolute (n : ℕ) :
    Has.Core.projectiveSpace S n ⟶ ProjectiveSpace.projectiveSpace n :=
  pullback.fst _ _ ≫
    Polynomial.ProjectiveCoefficientMap.GradedHilbert.polynomialProjectiveCoefficientMap
      (n := n) (Scheme.ΓSpecIso (.of ℂ)).inv.hom

private theorem relativeToAbsolute_isPullback (n : ℕ) :
    IsPullback (relativeToAbsolute n) (Has.Core.projectiveSpaceProjection S n)
      (ProjectiveSpace.projectiveSpaceToBase n) (𝟙 S) := by
  let a := (Scheme.ΓSpecIso (.of ℂ)).inv.hom
  let q := Polynomial.ProjectiveCoefficientMap.GradedHilbert.polynomialProjectiveCoefficientMap
    (n := n) a
  let g := Spec.map (CommRingCat.ofHom a)
  have hg : S.toSpecΓ ≫ g = 𝟙 S := toSpecΓ_SpecMap_ΓSpecIso_inv _
  let : Algebra ℂ Γ(S, ⊤) := a.toAlgebra
  have h₁ : IsPullback q (Has.Core.projectiveSpaceMap Γ(S, ⊤) n)
      (Has.Core.projectiveSpaceMap ℂ n) g :=
    Polynomial.ProjectiveBaseChange.GradedHilbert.polynomialProjective_isPullback
  have h := (IsPullback.of_hasPullback
    (Has.Core.projectiveSpaceMap Γ(S, ⊤) n) S.toSpecΓ).paste_horiz h₁
  rw [complexProjectiveSpace_map, hg] at h
  exact h

/-- The projective space used in the Hilbert presentation over
`Spec ℂ` is isomorphic to the absolute complex projective space. -/
def hilbertComplexProjectiveSpaceIso (n : ℕ) :
    Has.Core.projectiveSpace S n ≅ ProjectiveSpace.projectiveSpace n := by
  let : IsIso (relativeToAbsolute n) := (relativeToAbsolute_isPullback n).isIso_fst_of_isIso
  exact asIso (relativeToAbsolute n)

theorem hilbertComplexProjectiveSpaceIso_over (n : ℕ) :
    (hilbertComplexProjectiveSpaceIso n).hom ≫ ProjectiveSpace.projectiveSpaceToBase n =
      Has.Core.projectiveSpaceProjection S n :=
  (relativeToAbsolute_isPullback n).w.trans (Category.comp_id _)

/-- Transport the given closed immersion without changing its source
or the projective dimension. -/
def absoluteComplexHilbertPresentation {X : Over S} (B : Has.Core.ProjectivePresentation X) :
    SmoothProjective.ProjectivePresentation X.left X.hom where
  ambientDimension := B.dimension
  embedding := B.embedding ≫ (hilbertComplexProjectiveSpaceIso B.dimension).hom
  closedImmersion := by
    let : IsClosedImmersion B.embedding := B.closed
    infer_instance
  over_base := by rw [Category.assoc, hilbertComplexProjectiveSpaceIso_over, B.over_base]

#print axioms hilbertComplexProjectiveSpaceIso_over
#print axioms absoluteComplexHilbertPresentation

end
end Mumford.Betti
