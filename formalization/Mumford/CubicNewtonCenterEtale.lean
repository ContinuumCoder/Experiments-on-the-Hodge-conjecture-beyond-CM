import Mumford.CubicNewtonCorrectionCenter
import Mumford.CubicPolynomialGraphEtale
import OAI.AlgebraicGeometry.Resolution.Blowups.Blowup.FlatBaseChange

/-! The finite-order center is transported across a native étale
chart through the origin, so both blowups have the same pullback. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory MvPolynomial
open Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section
set_option maxHeartbeats 6200000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
universe u

abbrev correctionJacobian (D : Fin 4 → BranchPolynomial ℂ) :=
  polynomialGraphJacobian (Equiv.refl (Fin 5)) (newtonCorrection D)

abbrev correctionJacobianRing (D : Fin 4 → BranchPolynomial ℂ) :=
  Localization.Away (correctionJacobian D)

abbrev CorrectionCenterRing (D : Fin 4 → BranchPolynomial ℂ) (d : NewtonAmbientRing) :=
  Localization.Away (algebraMap NewtonAmbientRing (correctionJacobianRing D) d)

def correctionCenterMap (D : Fin 4 → BranchPolynomial ℂ) (d : NewtonAmbientRing) :
    NewtonAmbientRing →+* CorrectionCenterRing D d :=
  (algebraMap (correctionJacobianRing D) (CorrectionCenterRing D d)).comp
    (algebraMap NewtonAmbientRing (correctionJacobianRing D))

private theorem originIdeal_vanishes_at_origin :
    newtonOriginIdeal ≤ RingHom.ker (eval (0 : Fin 5 → ℂ)) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  simp [RingHom.mem_ker]

theorem correctionCenter_neighborhood (D : Fin 4 → BranchPolynomial ℂ)
    (hD : ∀ i, (D i).IsHomogeneous 2) :
    ∃ d : NewtonAmbientRing, d - 1 ∈ newtonOriginIdeal ∧
      let f := correctionCenterMap D d
      let g := f.comp (newtonCorrection D).toRingHom
      f.Etale ∧ g.Etale ∧ (correctedOriginCenter D).map g = ampleMonomialIdeal.map f ∧
      ∃ point : CorrectionCenterRing D d →+* ℂ, point.comp f = eval (0 : Fin 5 → ℂ) := by
  have hQuadratic := newtonCorrectionVector_quadratic D hD
  have hTangent := quadraticSubstitution_sub_mem _ hQuadratic
  obtain ⟨d,hd,hMap⟩ := tangentOrigin_on_open newtonOriginIdeal (newtonCorrection D).toRingHom
    hTangent (idealOfVars_fg _ _)
  let R := NewtonAmbientRing
  let L := correctionJacobianRing D
  let B := CorrectionCenterRing D d
  let f₀ := algebraMap R L
  let f₁ := algebraMap L B
  let f := correctionCenterMap D d
  let g := f.comp (newtonCorrection D).toRingHom
  have hf₀ : f₀.Etale := by
    apply (RingHom.etale_algebraMap (R := R) (S := L)).mpr
    exact Algebra.Etale.of_isLocalizationAway (correctionJacobian D)
  have hf₁ : f₁.Etale := by
    apply (RingHom.etale_algebraMap (R := L) (S := B)).mpr
    exact Algebra.Etale.of_isLocalizationAway (f₀ d)
  have hf : f.Etale := RingHom.Etale.stableUnderComposition f₀ f₁ hf₀ hf₁
  have hg₀ : (f₀.comp (newtonCorrection D).toRingHom).Etale := polynomialGraphLocal_etale _ _
  have hg : g.Etale := by
    change ((f₁.comp f₀).comp (newtonCorrection D).toRingHom).Etale
    rw [RingHom.comp_assoc]
    exact RingHom.Etale.stableUnderComposition _ f₁ hg₀ hf₁
  have hUnit : IsUnit (f d) := IsLocalization.Away.algebraMap_isUnit (f₀ d)
  have hCenter := tangentCenter_map_comap newtonOriginIdeal ampleMonomialIdeal (newtonCorrection D).toRingHom
    hTangent 90 originIdeal_pow_le_ampleMonomialIdeal f (hMap B f hUnit)
  have hJ := quadraticGraphJacobian_at_origin_ne_zero (newtonCorrectionVector D) hQuadratic
  let e₀ : L →+* ℂ := IsLocalization.Away.lift (correctionJacobian D) (isUnit_iff_ne_zero.mpr hJ)
  have hEvalD : eval (0 : Fin 5 → ℂ) d = 1 := by
    have h := RingHom.mem_ker.mp (originIdeal_vanishes_at_origin hd)
    rwa [map_sub,map_one,sub_eq_zero] at h
  have hUnitD : IsUnit (e₀ (f₀ d)) := by
    rw [show e₀ (f₀ d) = eval (0 : Fin 5 → ℂ) d from IsLocalization.Away.lift_eq _ _ _,
      hEvalD]
    exact isUnit_one
  let point : B →+* ℂ := IsLocalization.Away.lift (f₀ d) hUnitD
  refine ⟨d,hd,hf,hg,hCenter,point,?_⟩
  change point.comp (f₁.comp f₀) = _
  rw [← RingHom.comp_assoc]
  rw [show point.comp f₁ = e₀ from IsLocalization.Away.lift_comp _ _]
  exact IsLocalization.Away.lift_comp _ _

theorem affineBlowup_etaleCenter_pullback {R B : Type u} [CommRing R] [CommRing B]
    (I : Ideal R) (f : R →+* B) (hf : f.Etale) :
    IsPullback (ReesMap.Construction.affineBlowupMap I f)
      (ReesGrading.Construction.affineBlowupToSpec (I.map f)) (ReesGrading.Construction.affineBlowupToSpec I)
      (Spec.map (CommRingCat.ofHom f)) := by
  letI := f.toAlgebra
  letI := hf.toAlgebra
  exact Blowup.FlatBaseChange.Construction.affineBlowup_flat_isPullback I

#print axioms correctionCenter_neighborhood
#print axioms affineBlowup_etaleCenter_pullback

end
end Mumford.Cubic.Toric
