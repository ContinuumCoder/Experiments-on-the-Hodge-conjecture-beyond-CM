import OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! A fixed relative projective embedding gives the chosen projective
embedding of every scalar fibre. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {X S : Scheme.{0}} (f : X ⟶ S) (b : S ⟶ complexBase)
  (p : complexBase ⟶ S) (hp : p ≫ b = 𝟙 _)
  (n : ℕ) (i : X ⟶ pullback (projectiveSpaceToBase n) b)
  [IsClosedImmersion i] (hi : i ≫ pullback.snd _ _ = f)

private abbrev F := pullback f p

private def projectiveSpaceAtScalar : projectiveSpace n ⟶ pullback (projectiveSpaceToBase n) b :=
  pullback.lift (𝟙 _) (projectiveSpaceToBase n ≫ p) (by rw [Category.id_comp,Category.assoc,hp,Category.comp_id])

private theorem projectiveSpaceAtScalar_cartesian :
    IsPullback (projectiveSpaceAtScalar b p hp n) (projectiveSpaceToBase n) (pullback.snd _ _) p := by
  let q := projectiveSpaceToBase n
  have H : IsPullback (𝟙 (projectiveSpace n)) q q (p ≫ b) := by
    rw [hp]
    exact IsPullback.of_horiz_isIso (by simp)
  have h₁ : projectiveSpaceAtScalar b p hp n ≫ pullback.fst q b = 𝟙 _ := pullback.lift_fst _ _ _
  have h₂ : projectiveSpaceAtScalar b p hp n ≫ pullback.snd q b = q ≫ p := pullback.lift_snd _ _ _
  rw [← h₁] at H
  exact H.of_right h₂ (IsPullback.of_hasPullback q b)

def relativeProjectiveScalarEmbedding : F f p ⟶ projectiveSpace n :=
  pullback.fst f p ≫ i ≫ pullback.fst _ _

include hp hi in
theorem relativeProjectiveScalarEmbedding_over :
    relativeProjectiveScalarEmbedding f b p n i ≫ projectiveSpaceToBase n = pullback.snd f p := by
  delta relativeProjectiveScalarEmbedding
  rw [Category.assoc,Category.assoc,pullback.condition,← Category.assoc i,hi,
    ← Category.assoc (pullback.fst f p),pullback.condition,Category.assoc,hp,Category.comp_id]

include hi in
private theorem relativeProjectiveScalarEmbedding_cartesian :
    IsPullback (relativeProjectiveScalarEmbedding f b p n i) (pullback.fst f p)
      (projectiveSpaceAtScalar b p hp n) i := by
  let j := relativeProjectiveScalarEmbedding f b p n i
  let k := projectiveSpaceAtScalar b p hp n
  let q := projectiveSpaceToBase n
  let r := pullback.snd q b
  have hTop : j ≫ k = pullback.fst f p ≫ i := by
    apply pullback.hom_ext
    · change j ≫ k ≫ pullback.fst q b = _
      rw [show k ≫ pullback.fst q b = 𝟙 _ from pullback.lift_fst _ _ _,Category.comp_id]
      exact (Category.assoc _ _ _).symm
    · change j ≫ k ≫ r = _
      rw [show k ≫ r = q ≫ p from pullback.lift_snd _ _ _,← Category.assoc j,
        relativeProjectiveScalarEmbedding_over f b p hp n i hi,Category.assoc,hi]
      exact pullback.condition.symm
  have hOut : IsPullback (j ≫ q) (pullback.fst f p) p (i ≫ r) := by
    rw [relativeProjectiveScalarEmbedding_over f b p hp n i hi,hi]
    exact (IsPullback.of_hasPullback f p).flip
  exact hOut.of_right hTop (projectiveSpaceAtScalar_cartesian b p hp n).flip

def relativeProjectiveScalarPresentation :
    ProjectivePresentation (F f p) (pullback.snd f p) where
  ambientDimension := n
  embedding := relativeProjectiveScalarEmbedding f b p n i
  closedImmersion := MorphismProperty.of_isPullback
    (relativeProjectiveScalarEmbedding_cartesian f b p hp n i hi).flip inferInstance
  over_base := relativeProjectiveScalarEmbedding_over f b p hp n i hi

def relativeProjectiveScalarVariety (hSmooth : Smooth (pullback.snd f p)) (hInt : IsIntegral (F f p)) :
    IntegralProjectiveVariety :=
  ⟨⟨F f p,pullback.snd f p,relativeProjectiveScalarPresentation f b p hp n i hi,hSmooth⟩,hInt⟩

#print axioms relativeProjectiveScalarVariety

end
end MumfordUpstream
