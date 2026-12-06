import MumfordUpstream.CubicRelativeTwoCenterEtale
import MumfordUpstream.CubicRelativeToricBlowup
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! The relative compact modification is étale-locally the genuine relative Newton blowup. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000
set_option maxRecDepth 7600

variable {R : Type} [CommRing R] [Algebra ℂ R] [Nontrivial R]

private abbrev P := RelativeNewtonCoordinates R

private theorem affineBlowup_equalCenter_pullback {A B : Type} [CommRing A] [CommRing B]
    (I J : Ideal A) (f g : A →+* B) (hg : g.Etale) (h : J.map g = I.map f) :
    ∃ a : ReesGrading.Construction.affineBlowup (I.map f) ⟶ ReesGrading.Construction.affineBlowup J,
      IsPullback a (ReesGrading.Construction.affineBlowupToSpec (I.map f))
        (ReesGrading.Construction.affineBlowupToSpec J) (Spec.map (CommRingCat.ofHom g)) := by
  rw [← h]
  exact ⟨ReesMap.Construction.affineBlowupMap J g, affineBlowup_etaleCenter_pullback J g hg⟩

/-- Both blowups become cartesian over the same affine étale neighborhood,
and that neighborhood retains the entire chosen section. -/
theorem cubicRelativeCorrectedModification_commonNewton
    (e : Fin 2 → P (R := R) ≃ₐ[R] P (R := R)) (p : Fin 2 → Fin 5 → R)
    (he : ∀ j, (eval 0).comp (e j).toRingHom = eval (p j))
    (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2)
    (j : Fin 2) (x : P (R := R)) (hOther : eval (p (1-j)) x = 0)
    (hOwn : IsUnit (eval (p j) x)) :
    let M := cubicRelativeCorrectedModification e p he D hD
    let I := relativeAmpleMonomialIdeal R
    ∃ (B : CommRingCat.{0}) (f g : P (R := R) →+* B),
      let Y := ReesGrading.Construction.affineBlowup (I.map f)
      let π := ReesGrading.Construction.affineBlowupToSpec (I.map f)
      let fSpec := Spec.map (CommRingCat.ofHom f)
      let gSpec := Spec.map (CommRingCat.ofHom g)
      ∃ (a : Y ⟶ M.globalModel) (b : Y ⟶ ReesGrading.Construction.affineBlowup I),
        IsPullback a π M.toBase (gSpec ≫ cubicRelativeFiniteAffineEmbedding R) ∧
        IsPullback b π (ReesGrading.Construction.affineBlowupToSpec I) fSpec ∧
        Etale fSpec ∧ Etale gSpec ∧
        (relativeFramedCenter (e 0) (D 0) ⊓ relativeFramedCenter (e 1) (D 1)).map g = I.map f ∧
        g = (f.comp (quadraticSubstitution (relativeNewtonCorrectionVector (D j))).toRingHom).comp (e j).toRingHom ∧
        ∃ point : B →+* R, point.comp f = eval 0 ∧ point.comp g = eval (p j) := by
  let M := cubicRelativeCorrectedModification e p he D hD
  let I := relativeAmpleMonomialIdeal R
  let J := relativeFramedCenter (e 0) (D 0) ⊓ relativeFramedCenter (e 1) (D 1)
  obtain ⟨B,f,g,point,hf,hg,hI,hPoint,hPoint',hNorm⟩ := relativeFramedCenters_commonEtale e p he D hD j x hOther hOwn
  obtain ⟨a,ha⟩ := affineBlowup_equalCenter_pullback I J f g hg hI
  let b := ReesMap.Construction.affineBlowupMap I f
  have hfSpec : Etale (Spec.map (CommRingCat.ofHom f)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom f)).mpr hf
  have hgSpec : Etale (Spec.map (CommRingCat.ofHom g)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom g)).mpr hg
  exact ⟨B,f,g,a ≫ M.localInclusion,b,ha.paste_horiz M.local_isPullback,
    affineBlowup_etaleCenter_pullback I f hf,hfSpec,hgSpec,hI,hNorm,point,hPoint,hPoint'⟩

#print axioms cubicRelativeCorrectedModification_commonNewton

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
