import MumfordUpstream.GaussianQuotientFamily
import OAI.AlgebraicGeometry.HilbertScheme.Presentations.Has
import OAI.AlgebraicGeometry.HilbertScheme.Presentations.Relative.ProjectiveBaseChange

/-! The finite original Gaussian parameter chart has a projective
presentation in the native relative Hilbert construction. -/

namespace MumfordUpstream.GaussianWeierstrassGraphComparison

open AlgebraicGeometry CategoryTheory Limits Polynomial
open Mumford.Cubic Mumford.Betti MumfordUpstream.CyclicPeriodCompactCurve
open OAI.AlgebraicGeometry OAI.AlgebraicGeometry.HilbertScheme.Presentations
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.PiExponent

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

private abbrev CS := Over Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev C₀ := Foundations.Scheme.ProjectiveSpace.complexBase
private abbrev P (n : ℕ) := Foundations.Scheme.ProjectiveSpace.projectiveSpace n
private abbrev Q (n : ℕ) := Foundations.Scheme.ProjectiveSpace.projectiveSpaceToBase n
private abbrev A (S : CS) (n : ℕ) := Has.Core.projectiveSpace S.left n
private abbrev a (S : CS) (n : ℕ) := Has.Core.projectiveSpaceProjection S.left n

private theorem projectiveSpaceMap_eq (n : ℕ) : Has.Core.projectiveSpaceMap ℂ n = Q n := by
  change Has.Core.projectiveSpaceMap ℂ n = Foundations.Scheme.ProjectiveSpace.projectiveSpaceToBase n
  unfold Has.Core.projectiveSpaceMap Foundations.Scheme.ProjectiveSpace.projectiveSpaceToBase
  congr 1

private abbrev Γ (S : CS) := Γ(S.left, ⊤)
private def scalarRingHom (S : CS) : ℂ →+* Γ S :=
  ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ S.hom.appTop).hom

private theorem scalarRingHom_over (S : CS) :
    S.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (scalarRingHom S)) = S.hom := by
  change S.left.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ S.hom.appTop) = _
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
    Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

private def projectiveToAbsolute (S : CS) (n : ℕ) : A S n ⟶ P n :=
  pullback.fst _ _ ≫ Polynomial.ProjectiveCoefficientMap.GradedHilbert.polynomialProjectiveCoefficientMap
    (n := n) (scalarRingHom S)

private theorem projectiveToAbsolute_isPullback (S : CS) (n : ℕ) :
    IsPullback (projectiveToAbsolute S n) (a S n) (Q n) S.hom := by
  let : Algebra ℂ (Γ S) := (scalarRingHom S).toAlgebra
  have h₁ : IsPullback
      (Polynomial.ProjectiveCoefficientMap.GradedHilbert.polynomialProjectiveCoefficientMap (n := n)
        (scalarRingHom S))
      (Has.Core.projectiveSpaceMap (Γ S) n) (Has.Core.projectiveSpaceMap ℂ n)
      (Spec.map (CommRingCat.ofHom (scalarRingHom S))) :=
    Polynomial.ProjectiveBaseChange.GradedHilbert.polynomialProjective_isPullback
  have h₂ := (IsPullback.of_hasPullback
    (Has.Core.projectiveSpaceMap (Γ S) n) S.left.toSpecΓ).paste_horiz h₁
  rw [projectiveSpaceMap_eq,scalarRingHom_over] at h₂
  exact h₂

/-- A map from a projective complex variety to a separated complex base
has a native relative projective presentation. -/
def projectivePresentationOver (W : Variety) (S : CS) (f : W.toOver ⟶ S)
    (hS : IsSeparated S.hom) : Has.Core.ProjectivePresentation (Over.mk f.left) := by
  let n := W.presentation.ambientDimension
  let j := projectiveToAbsolute S n
  let hJ := projectiveToAbsolute_isPullback S n
  let i := W.presentation.embedding
  have hi : i ≫ Q n = W.structureMap := W.presentation.projective.over_base
  have h : i ≫ Q n = f.left ≫ S.hom := hi.trans f.w.symm
  let g := hJ.lift i f.left h
  have hg : g ≫ j = i := hJ.lift_fst _ _ _
  let : IsSeparated j := MorphismProperty.of_isPullback (P := @IsSeparated) hJ.flip hS
  let : IsClosedImmersion (g ≫ j) := hg.symm ▸ W.presentation.projective.closedImmersion
  exact ⟨n,g,IsClosedImmersion.of_comp g j,hJ.lift_snd _ _ _⟩

/-- The actual base change of a chosen projective presentation is again
a projective presentation, in the relative polynomial model. -/
def projectivePresentationBaseChange {X S T : Scheme} {f : X ⟶ S}
    (D : Has.Core.ProjectivePresentation (Over.mk f)) (k : T ⟶ S) :
    Has.Core.ProjectivePresentation (Over.mk (pullback.snd f k)) := by
  let n := D.dimension
  let j := Relative.ProjectiveBaseChange.GradedHilbert.relativeProjectiveBaseMap k n
  let h := Relative.ProjectiveBaseChange.GradedHilbert.relativeProjectiveBaseMap_isPullback k n
  let x := (pullback.fst f k : pullback f k ⟶ X)
  let y := (pullback.snd f k : pullback f k ⟶ T)
  have hc : (x ≫ D.embedding) ≫ Has.Core.projectiveSpaceProjection S n = y ≫ k := by
    rw [Category.assoc, D.over_base]
    exact pullback.condition
  let e := h.lift (x ≫ D.embedding) y hc
  have he : e ≫ Has.Core.projectiveSpaceProjection T n = y := h.lift_snd _ _ _
  have he' : e ≫ j = x ≫ D.embedding := h.lift_fst _ _ _
  have hTop : IsPullback e x j D.embedding := by
    have hOut : IsPullback (e ≫ Has.Core.projectiveSpaceProjection T n)
        x k (D.embedding ≫ Has.Core.projectiveSpaceProjection S n) := by
      rw [he,D.over_base]
      exact (IsPullback.of_hasPullback f k).flip
    exact hOut.of_right he' h.flip
  exact ⟨n,e,MorphismProperty.of_isPullback (P := @IsClosedImmersion) hTop.flip D.closed,he⟩

/-- The morphism used by the Hilbert parameter schemes lies over exactly
the original affine Gaussian coordinate, before deleting any bad values. -/
abbrev gaussianFiniteFamily {p : IncidenceIndex → ℂ} (Y : GaussianQuotientFamily p) : Over (Spec (.of ℂ[X])) :=
  Over.mk (pullback.snd Y.parameter.left finiteParameterChartOver.left)

def gaussianFiniteFamilyProjectivePresentation {p : IncidenceIndex → ℂ}
    (Y : GaussianQuotientFamily p) :
    Has.Core.ProjectivePresentation (gaussianFiniteFamily Y) :=
  projectivePresentationBaseChange
    (projectivePresentationOver Y.W compactPeriodParameterLine Y.parameter
      (inferInstanceAs (IsSeparated (ProjectiveLine.structureMap ℂ)))) finiteParameterChartOver.left

abbrev gaussianFiniteFamilyPoint (z : ℂ) : C₀ ⟶ Spec (.of ℂ[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom z))

theorem gaussianFiniteFamilyPoint_over (z : ℂ) :
    gaussianFiniteFamilyPoint z ≫ finiteParameterChartOver.left = (finiteParameterPoint z).left := by
  change _ = Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := ℂ) z).toRingHom) ≫ finiteParameterChartOver.left
  congr 2

private theorem gaussianFiniteFibre_isPullback {p : IncidenceIndex → ℂ}
    (Y : GaussianQuotientFamily p) (z : ℂ) :
    IsPullback
      ((prod.snd : (Over.mk (gaussianFiniteFamilyPoint z) ⨯ gaussianFiniteFamily Y) ⟶
        gaussianFiniteFamily Y).left ≫ pullback.fst _ _)
      (Hilbert.Functor.ambientProjection (gaussianFiniteFamily Y) (Over.mk (gaussianFiniteFamilyPoint z)))
      Y.parameter.left (finiteParameterPoint z).left := by
  have h₁ := (Over.isPullback_of_binaryFan_isLimit _
    (prodIsProd (Over.mk (gaussianFiniteFamilyPoint z)) (gaussianFiniteFamily Y))).flip
  have h₂ := IsPullback.of_hasPullback Y.parameter.left finiteParameterChartOver.left
  have h := h₁.paste_horiz h₂
  change IsPullback _ _ Y.parameter.left (gaussianFiniteFamilyPoint z ≫ finiteParameterChartOver.left) at h
  rw [gaussianFiniteFamilyPoint_over] at h
  exact h

/-- The relative Hilbert fibre is precisely the original projective
fibre, including its structure map to the complex base. -/
def gaussianFiniteFibreIso {p : IncidenceIndex → ℂ}
    (Y : GaussianQuotientFamily p) (z : ℂ) :
    Hilbert.Functor.ambient (gaussianFiniteFamily Y) (Over.mk (gaussianFiniteFamilyPoint z)) ≅
      pullback Y.parameter.left (finiteParameterPoint z).left :=
  (gaussianFiniteFibre_isPullback Y z).isoPullback

theorem gaussianFiniteFibreIso_projection {p : IncidenceIndex → ℂ}
    (Y : GaussianQuotientFamily p) (z : ℂ) :
    (gaussianFiniteFibreIso Y z).hom ≫ pullback.snd _ _ =
      Hilbert.Functor.ambientProjection (gaussianFiniteFamily Y) (Over.mk (gaussianFiniteFamilyPoint z)) :=
  (gaussianFiniteFibre_isPullback Y z).isoPullback_hom_snd

theorem gaussianFiniteFibreIso_totalProjection {p : IncidenceIndex → ℂ}
    (Y : GaussianQuotientFamily p) (z : ℂ) :
    (gaussianFiniteFibreIso Y z).hom ≫ pullback.fst Y.parameter.left (finiteParameterPoint z).left =
      (prod.snd : Over.mk (gaussianFiniteFamilyPoint z) ⨯ gaussianFiniteFamily Y ⟶ gaussianFiniteFamily Y).left ≫
        pullback.fst Y.parameter.left finiteParameterChartOver.left :=
  (gaussianFiniteFibre_isPullback Y z).isoPullback_hom_fst

#print axioms gaussianFiniteFamilyProjectivePresentation
#print axioms gaussianFiniteFibreIso_projection
#print axioms gaussianFiniteFibreIso_totalProjection

end
end MumfordUpstream.GaussianWeierstrassGraphComparison
