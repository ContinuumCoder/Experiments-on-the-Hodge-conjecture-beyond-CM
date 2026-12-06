import MumfordUpstream.SchemeProjectiveFamilyPointProper
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! A fixed projective factor gives the same embedding after changing the base. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {P X S B T : Scheme.{0}} (p : P ⟶ T) (s : S ⟶ T) (b : B ⟶ T) (f : X ⟶ S)
  (α : B ⟶ S) (hα : α ≫ s = b)
  (j : X ⟶ pullback p s) (hj : j ≫ pullback.snd p s = f)

private def fixedProductChangeBase : pullback p b ⟶ pullback p s :=
  pullback.lift (pullback.fst p b) (pullback.snd p b ≫ α) (by rw [Category.assoc,hα]; exact pullback.condition)

include hα in
private theorem fixedProductChangeBase_isPullback :
    IsPullback (fixedProductChangeBase p s b α hα) (pullback.snd p b) (pullback.snd p s) α := by
  let k := fixedProductChangeBase p s b α hα
  have h₀ : k ≫ pullback.fst p s = pullback.fst p b := pullback.lift_fst _ _ _
  have h₁ : k ≫ pullback.snd p s = pullback.snd p b ≫ α := pullback.lift_snd _ _ _
  have h : IsPullback (k ≫ pullback.fst p s) (pullback.snd p b) p (α ≫ s) := by
    rw [h₀,hα]
    exact IsPullback.of_hasPullback p b
  exact h.of_right h₁ (IsPullback.of_hasPullback p s)

include hα hj in
/-- The two projections of the relative embedding after base change
retain the chosen projective embedding and the chosen base projection. -/
def fixedProductClosedEmbeddingBaseChange : pullback f α ⟶ pullback p b :=
  pullback.lift (pullback.fst f α ≫ j ≫ pullback.fst p s) (pullback.snd f α) (by
    rw [Category.assoc,Category.assoc,pullback.condition,← Category.assoc j,hj,← Category.assoc (pullback.fst f α),
      pullback.condition,Category.assoc,hα])

theorem fixedProductClosedEmbeddingBaseChange_fst :
    fixedProductClosedEmbeddingBaseChange p s b f α hα j hj ≫ pullback.fst p b =
      pullback.fst f α ≫ j ≫ pullback.fst p s := pullback.lift_fst _ _ _

theorem fixedProductClosedEmbeddingBaseChange_snd :
    fixedProductClosedEmbeddingBaseChange p s b f α hα j hj ≫ pullback.snd p b = pullback.snd f α :=
  pullback.lift_snd _ _ _

theorem fixedProductClosedEmbeddingBaseChange_isClosed [IsClosedImmersion j] :
    IsClosedImmersion (fixedProductClosedEmbeddingBaseChange p s b f α hα j hj) := by
  let i := fixedProductClosedEmbeddingBaseChange p s b f α hα j hj
  let k := fixedProductChangeBase p s b α hα
  have h₀ : k ≫ pullback.fst p s = pullback.fst p b := pullback.lift_fst _ _ _
  have h₁ : k ≫ pullback.snd p s = pullback.snd p b ≫ α := pullback.lift_snd _ _ _
  have hT : i ≫ k = pullback.fst f α ≫ j := by
    apply pullback.hom_ext
    · rw [Category.assoc,h₀,fixedProductClosedEmbeddingBaseChange_fst,Category.assoc]
    · rw [Category.assoc,h₁,← Category.assoc i,fixedProductClosedEmbeddingBaseChange_snd,
        Category.assoc,hj,pullback.condition]
  have h : IsPullback (i ≫ pullback.snd p b) (pullback.fst f α) α (j ≫ pullback.snd p s) := by
    rw [fixedProductClosedEmbeddingBaseChange_snd,hj]
    exact (IsPullback.of_hasPullback f α).flip
  have hPB := h.of_right hT (fixedProductChangeBase_isPullback p s b α hα).flip
  exact MorphismProperty.of_isPullback hPB.flip inferInstance

#print axioms fixedProductClosedEmbeddingBaseChange_isClosed

end
end MumfordUpstream
