import MumfordUpstream.FixedProjectiveProductBaseChange
import MumfordUpstream.NativeLineToricBaseChange

/-! The fixed relative projective presentation pulls back to the actual branch line. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.Comparison.Betti.SchemeProductTopology
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {R : Type} [CommRing R] [Algebra ℂ R] {X : Scheme.{0}}
  (d : Polynomial ℂ) (f : X ⟶ Spec (.of R)) (α : R →ₐ[ℂ] Localization.Away d) (n : ℕ)

private abbrev g := Spec.map (CommRingCat.ofHom α.toRingHom)
private abbrev S := affineSchemeOver ℂ R
private abbrev B := affineSchemeOver ℂ (Localization.Away d)

theorem relativeProjectiveLineEmbedding (i : X ⟶ pullback (projectiveSpaceToBase n) (S (R := R)).hom)
    [IsClosedImmersion i] (hi : i ≫ pullback.snd _ _ = f) :
    ∃ j : relativeLineFamily d f α ⟶ productScheme (Over.mk (projectiveSpaceToBase n)) (B d),
      IsClosedImmersion j.left ∧ j ≫ productRight _ _ = relativeLineFamilyProjection d f α ∧
      (j ≫ productLeft _ _).left = pullback.fst f (g d α) ≫ i ≫ pullback.fst _ _ := by
  have hBase : g d α ≫ (S (R := R)).hom = (B d).hom := (affineAlgHomOverSpecEquiv ℂ _ _ α).w
  let j₀ := fixedProductClosedEmbeddingBaseChange (projectiveSpaceToBase n) (S (R := R)).hom (B d).hom f _ hBase i hi
  have hOver : j₀ ≫ (productScheme (Over.mk (projectiveSpaceToBase n)) (B d)).hom =
      (relativeLineFamily d f α).hom := by
    change j₀ ≫ pullback.snd (projectiveSpaceToBase n) (B d).hom ≫ (B d).hom = _
    have h := fixedProductClosedEmbeddingBaseChange_snd (projectiveSpaceToBase n) (S (R := R)).hom
      (B d).hom f (g d α) hBase i hi
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (B d).hom) h)
  let j : relativeLineFamily d f α ⟶ productScheme (Over.mk (projectiveSpaceToBase n)) (B d) :=
    Over.homMk j₀ hOver
  refine ⟨j,fixedProductClosedEmbeddingBaseChange_isClosed _ _ _ _ _ hBase i hi,
    Over.OverMorphism.ext (fixedProductClosedEmbeddingBaseChange_snd _ _ _ _ _ hBase i hi),?_⟩
  exact fixedProductClosedEmbeddingBaseChange_fst _ _ _ _ _ hBase i hi

#print axioms relativeProjectiveLineEmbedding

end
end MumfordUpstream.CubicAmbientTopology
