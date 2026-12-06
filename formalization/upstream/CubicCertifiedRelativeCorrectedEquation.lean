import MumfordUpstream.CubicCertifiedCorrectedModification
import MumfordUpstream.CubicRelativeCommonModification

/-! On both common relative étale charts, the original cubic pulls back to the corrected Newton equation. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open MumfordUpstream.CubicWitnessFiniteAffineAmbient
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

section

variable {R : Type} [CommRing R]

private theorem relativeQuadraticCorrection_rename (D : Fin 4 → BranchPolynomial R) (F : BranchPolynomial R) :
    quadraticSubstitution (relativeNewtonCorrectionVector D) (rename branchNewtonIndex F) =
      rename branchNewtonIndex (branchCorrection D F) := by
  have h : (quadraticSubstitution (relativeNewtonCorrectionVector D)).comp (rename branchNewtonIndex) =
      (rename branchNewtonIndex).comp (branchCorrection D) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [quadraticSubstitution,relativeNewtonCorrectionVector,branchCorrection,
      branchNewtonIndex,branchToNewton,variableIndex]
  exact DFunLike.congr_fun h F

theorem relativeQuadraticCorrection_equation (D : Fin 4 → BranchPolynomial R) (F : BranchPolynomial R) :
    quadraticSubstitution (relativeNewtonCorrectionVector D) (X (0 : Fin 5)^2 + rename branchNewtonIndex F) =
      X (0 : Fin 5)^2 + rename branchNewtonIndex (branchCorrection D F) := by
  have hz : quadraticSubstitution (relativeNewtonCorrectionVector D) (X (0 : Fin 5)) = X 0 := by
    simp [quadraticSubstitution,relativeNewtonCorrectionVector]
  rw [map_add,map_pow,hz,relativeQuadraticCorrection_rename]

private theorem constants_of_relative_coordinate_change {B : Type} [CommRing B]
    (f g : RelativeNewtonCoordinates R →+* B) (e : RelativeNewtonCoordinates R ≃ₐ[R] RelativeNewtonCoordinates R)
    (D : Fin 4 → BranchPolynomial R)
    (h : g = (f.comp (quadraticSubstitution (relativeNewtonCorrectionVector D)).toRingHom).comp e.toRingHom) :
    f.comp (C : R →+* RelativeNewtonCoordinates R) = g.comp C := by
  apply RingHom.ext
  intro r
  rw [h]
  change f (C r) = f (quadraticSubstitution (relativeNewtonCorrectionVector D) (e (C r)))
  have h₀ : e (C r) = C r := e.commutes r
  have h₁ : quadraticSubstitution (relativeNewtonCorrectionVector D) (C r) = C r :=
    (quadraticSubstitution (relativeNewtonCorrectionVector D)).commutes r
  rw [h₀,h₁]

end

private abbrev R := CertifiedFrameRing
private abbrev P := RelativeNewtonCoordinates R

def certifiedRelativeNewtonEquation (D : Fin 4 → BranchPolynomial R) (j : Fin 2) : P :=
  X 0^2 + rename branchNewtonIndex (branchCorrection D (certifiedRelativeFramedBranch j))

theorem certifiedRelativeCorrectedEquation_pullback (D : Fin 4 → BranchPolynomial R) (j : Fin 2) :
    quadraticSubstitution (relativeNewtonCorrectionVector D)
        (certifiedRelativeFrameEquiv j certifiedRelativeFiniteEquation) = certifiedRelativeNewtonEquation D j := by
  rw [certifiedRelativeFrameEquiv_equation,relativeQuadraticCorrection_equation]
  rfl

/-- The two blowups, their section lifts, and their defining equations
agree on the same relative étale comparison. -/
theorem exists_certifiedRelativeCommonModification
    (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2) (j : Fin 2) :
    let M := certifiedRelativeCorrectedModification D hD
    let I := relativeAmpleMonomialIdeal R
    ∃ (B : CommRingCat.{0}) (f g : P →+* B),
      let Y := ReesGrading.Construction.affineBlowup (I.map f)
      let π := ReesGrading.Construction.affineBlowupToSpec (I.map f)
      let fSpec := Spec.map (CommRingCat.ofHom f)
      let gSpec := Spec.map (CommRingCat.ofHom g)
      ∃ (a : Y ⟶ M.globalModel) (b : Y ⟶ ReesGrading.Construction.affineBlowup I),
        IsPullback a π M.toBase (gSpec ≫ cubicRelativeFiniteAffineEmbedding R) ∧
        IsPullback b π (ReesGrading.Construction.affineBlowupToSpec I) fSpec ∧
        Etale fSpec ∧ Etale gSpec ∧
        (relativeFramedCenter (certifiedRelativeFrameEquiv 0) (D 0) ⊓
          relativeFramedCenter (certifiedRelativeFrameEquiv 1) (D 1)).map g = I.map f ∧
        f.comp (MvPolynomial.C : R →+* P) = g.comp MvPolynomial.C ∧
        g certifiedRelativeFiniteEquation = f (certifiedRelativeNewtonEquation (D j) j) ∧
        ∃ point : B →+* R, point.comp f = eval 0 ∧ point.comp g = eval (certifiedRelativeCenter j) := by
  obtain ⟨B,f,g,a,b,ha,hb,hf,hg,hI,hNorm,hp⟩ := cubicRelativeCorrectedModification_commonNewton
    certifiedRelativeFrameEquiv certifiedRelativeCenter certifiedRelativeFrameEquiv_origin D hD j
    (certifiedRelativeOppositeCenterEquation j) (certifiedRelativeOppositeCenterEquation_eval j)
    (certifiedRelativeOppositeCenterEquation_isUnit j)
  refine ⟨B,f,g,a,b,ha,hb,hf,hg,hI,
    constants_of_relative_coordinate_change f g (certifiedRelativeFrameEquiv j) (D j) hNorm,?_,hp⟩
  rw [hNorm]
  change f (quadraticSubstitution (relativeNewtonCorrectionVector (D j))
    (certifiedRelativeFrameEquiv j certifiedRelativeFiniteEquation)) = _
  exact congrArg f (certifiedRelativeCorrectedEquation_pullback (D j) j)

#print axioms exists_certifiedRelativeCommonModification

end
end MumfordUpstream.CubicAmbientTopology
