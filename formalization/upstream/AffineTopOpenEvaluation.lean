import OAI.AlgebraicGeometry.Comparison.Betti.Open.EvaluationNaturality
import OAI.AlgebraicGeometry.Comparison.Betti.Open.ExteriorPresheaf

/-! Evaluation on an actual affine image is evaluation of its pulled-back
regular section under the affine coordinate algebra. -/

namespace MumfordUpstream.AffineTopOpenEvaluation

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open OAI.AlgebraicGeometry.Comparison.Betti Open
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

theorem sectionEvaluationOn_top (X : Over complexBase) (x : schemeComplexPoints X) (s : Γ(X.left,⊤)) :
    AffineIsoEvaluation.sectionEvaluationOn X ⊤ s ⟨x,trivial⟩ = RegularFunctions.globalEvaluation x s := by
  let U : X.left.Opens := ⊤
  let P : AffineIsoEvaluation.analyticOpen X U := ⟨x,trivial⟩
  let j := AffineIsoEvaluation.openInclusion X U
  let y := (AffineIsoEvaluation.openPointHomeomorph X U).symm P
  have h : schemeComplexPoints.map j y = x := by
    have H := congrArg Subtype.val ((AffineIsoEvaluation.openPointHomeomorph X U).apply_symm_apply P)
    rw [AffineIsoEvaluation.openPointHomeomorph_val] at H
    exact H
  have hT : j.left.appTop = U.topIso.inv := by
    change U.ι.app U = U.topIso.inv
    rw [U.ι.app_eq_appLE]
    exact AffineIsoEvaluation.openTopIso_appLE X U
  change RegularFunctions.globalEvaluation y (U.topIso.inv s) = _
  rw [← hT]
  exact (RegularFunctions.globalEvaluation_map j y s).symm.trans
    (congrArg (fun z => RegularFunctions.globalEvaluation z s) h)

variable {Z : Over complexBase} (A : CommAlgCat ℂ) (j : affineSchemeOver ℂ A ⟶ Z) [IsOpenImmersion j.left]

private abbrev U := j.left ''ᵁ (⊤ : (affineSchemeOver ℂ A).left.Opens)

def affineImagePoint (x : affineComplexPoints A) : AffineIsoEvaluation.analyticOpen Z (U A j) :=
  EvaluationNaturality.analyticOpenMap j (U A j) ⊤ (j.left.preimage_image_eq ⊤).ge
    ⟨affineSchemePointEquiv A x,trivial⟩

theorem affineImagePoint_val (x : affineComplexPoints A) :
    (affineImagePoint A j x).val = schemeComplexPoints.affinePointMap A j x := rfl

theorem sectionEvaluationOn_affineImage (x : affineComplexPoints A) (s : Γ(Z.left,U A j)) :
    AffineIsoEvaluation.sectionEvaluationOn Z (U A j) s (affineImagePoint A j x) =
      x ((Scheme.ΓSpecIso (CommRingCat.of A)).hom ((j.left.appIso ⊤).hom s)) := by
  let t := (j.left.appIso (⊤ : (affineSchemeOver ℂ A).left.Opens)).hom s
  have h := EvaluationNaturality.sectionEvaluationOn_appLE j (U A j) ⊤ (j.left.preimage_image_eq ⊤).ge
    s ⟨affineSchemePointEquiv A x,trivial⟩
  rw [← j.left.appIso_hom'] at h
  change AffineIsoEvaluation.sectionEvaluationOn (affineSchemeOver ℂ A) ⊤ t
    ⟨affineSchemePointEquiv A x,trivial⟩ = _ at h
  rw [sectionEvaluationOn_top,RegularFunctions.globalEvaluation_affine] at h
  exact h.symm

#print axioms sectionEvaluationOn_affineImage

end
end MumfordUpstream.AffineTopOpenEvaluation
