import MumfordUpstream.CubicWitnessProperModification
import MumfordUpstream.CubicWitnessCenterEtaleComparison
import Mumford.CubicToricBlowupProper
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! The actual compact modification and the Newton modification
have the same scheme-theoretic pullback through each pointed étale
coordinate comparison. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section
set_option maxHeartbeats 7800000
set_option maxRecDepth 10000

private theorem affineBlowup_through_equal_centers {R B : Type} [CommRing R] [CommRing B]
    (I J : Ideal R) (f g : R →+* B) (hg : g.Etale) (h : J.map g = I.map f) :
    ∃ a : ReesGrading.Construction.affineBlowup (I.map f) ⟶ ReesGrading.Construction.affineBlowup J,
      IsPullback a (ReesGrading.Construction.affineBlowupToSpec (I.map f))
        (ReesGrading.Construction.affineBlowupToSpec J) (Spec.map (CommRingCat.ofHom g)) := by
  rw [← h]
  exact ⟨ReesMap.Construction.affineBlowupMap J g, affineBlowup_etaleCenter_pullback J g hg⟩

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (j : Fin 2)

theorem witnessCompactModification_commonNewton_etale (hD : ∀ j i, (D j i).IsHomogeneous 2) :
    ∃ d : NewtonAmbientRing,
      let M := witnessCompactModification h₀ h₁ hA hdet D hD
      let B := WitnessCommonCenterRing h₀ h₁ hA hdet D j d
      let f : NewtonAmbientRing →+* B := witnessNormalizedEtaleMap h₀ h₁ hA hdet D j d
      let g : NewtonAmbientRing →+* B := witnessOriginalEtaleMap h₀ h₁ hA hdet D j d
      let I : Ideal B := ampleMonomialIdeal.map f
      let Y := @ReesGrading.Construction.affineBlowup B inferInstance I
      let π : Y ⟶ Spec (CommRingCat.of B) :=
        @ReesGrading.Construction.affineBlowupToSpec B inferInstance I
      let fSpec : Spec (CommRingCat.of B) ⟶ ambientNewtonSpace := Spec.map (CommRingCat.ofHom f)
      let gSpec : Spec (CommRingCat.of B) ⟶ ambientNewtonSpace := Spec.map (CommRingCat.ofHom g)
      ∃ (a : Y ⟶ M.globalModel) (b : Y ⟶ witnessNewtonScheme),
        IsPullback a π M.toBase (gSpec ≫ witnessFiniteAffineEmbedding) ∧
        IsPullback b π witnessNewtonToAmbient fSpec ∧ Etale fSpec ∧ Etale gSpec ∧
        (witnessAffineCenterUnion h₀ h₁ hA hdet D).map g = ampleMonomialIdeal.map f ∧
        ∃ point : B →+* ℂ, point.comp f = eval (0 : Fin 5 → ℂ) ∧
          point.comp g = eval (actualFramedCenter (witnessRows ℂ) 8 j) := by
  obtain ⟨d,hf,hg,hIdeals,p,hPoint⟩ := witnessCenter_commonEtale h₀ h₁ hA hdet D j hD
  let B := WitnessCommonCenterRing h₀ h₁ hA hdet D j d
  let f : NewtonAmbientRing →+* B := witnessNormalizedEtaleMap h₀ h₁ hA hdet D j d
  let g : NewtonAmbientRing →+* B := witnessOriginalEtaleMap h₀ h₁ hA hdet D j d
  let J := witnessAffineCenterUnion h₀ h₁ hA hdet D
  let M := witnessCompactModification h₀ h₁ hA hdet D hD
  obtain ⟨a,ha⟩ := affineBlowup_through_equal_centers (R := NewtonAmbientRing) (B := B)
    ampleMonomialIdeal J f g hg hIdeals
  let b := ReesMap.Construction.affineBlowupMap (R := NewtonAmbientRing) (S := B) ampleMonomialIdeal f
  let fBundled : CommRingCat.of NewtonAmbientRing ⟶ CommRingCat.of B := CommRingCat.ofHom f
  let gBundled : CommRingCat.of NewtonAmbientRing ⟶ CommRingCat.of B := CommRingCat.ofHom g
  have hfSpec : Etale (Spec.map fBundled) := by
    apply (HasRingHomProperty.Spec_iff (P := @Etale) (φ := fBundled)).mpr
    change RingHom.Etale (R := NewtonAmbientRing) (S := B) f
    exact hf
  have hgSpec : Etale (Spec.map gBundled) := by
    apply (HasRingHomProperty.Spec_iff (P := @Etale) (φ := gBundled)).mpr
    change RingHom.Etale (R := NewtonAmbientRing) (S := B) g
    exact hg
  have hOrigPoint : p.comp g = eval (actualFramedCenter (witnessRows ℂ) 8 j) := by
    apply RingHom.ext
    intro P
    let φ := (newtonCorrection (D j)).toRingHom
    let e := witnessFramePolynomialEquiv h₀ h₁ hA hdet j
    change p (f (φ (e P))) = eval (actualFramedCenter (witnessRows ℂ) 8 j) P
    have hΦ (x : NewtonAmbientRing) : eval (0 : Fin 5 → ℂ) (φ x) = eval 0 x := by
      have hT := quadraticSubstitution_sub_mem (newtonCorrectionVector (D j))
        (newtonCorrectionVector_quadratic (D j) (hD j)) x
      have hh : φ x - x ∈ newtonOriginIdeal := Ideal.pow_le_self (by decide : 2 ≠ 0) hT
      rwa [newtonOriginIdeal_eq_ker_eval,RingHom.mem_ker,map_sub,sub_eq_zero] at hh
    rw [show p (f (φ (e P))) = eval (0 : Fin 5 → ℂ) (φ (e P)) from DFunLike.congr_fun hPoint _,hΦ]
    change eval 0 (witnessFramePolynomialEquiv h₀ h₁ hA hdet j P) = _
    rw [witnessFramePolynomialEquiv,eval_affineFramePolynomialEquiv,map_zero,add_zero]
  refine ⟨d,a ≫ M.localInclusion,b ≫ witnessNewtonBlowupIso.inv,ha.paste_horiz M.local_isPullback,?_,
    hfSpec,hgSpec,hIdeals,p,hPoint,hOrigPoint⟩
  have hNew := affineBlowup_etaleCenter_pullback (R := NewtonAmbientRing) (B := B) ampleMonomialIdeal f hf
  refine hNew.of_iso (Iso.refl _) witnessNewtonBlowupIso.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [b]
  · simp only [Iso.refl_hom,Category.comp_id,Category.id_comp]
    rfl
  · change ampleBlowupStructure ≫ 𝟙 ambientNewtonSpace =
      witnessNewtonBlowupIso.inv ≫ witnessNewtonToAmbient
    rw [Category.comp_id,← witnessNewtonBlowup_base,Iso.inv_hom_id_assoc]
  · simp only [Iso.refl_hom,Category.comp_id,Category.id_comp]
    rfl

theorem witnessCompactModification_commonNewton (hD : ∀ j i, (D j i).IsHomogeneous 2) :
    ∃ d : NewtonAmbientRing,
      let M := witnessCompactModification h₀ h₁ hA hdet D hD
      let B := WitnessCommonCenterRing h₀ h₁ hA hdet D j d
      let f : NewtonAmbientRing →+* B := witnessNormalizedEtaleMap h₀ h₁ hA hdet D j d
      let g : NewtonAmbientRing →+* B := witnessOriginalEtaleMap h₀ h₁ hA hdet D j d
      let I : Ideal B := ampleMonomialIdeal.map f
      let Y := @ReesGrading.Construction.affineBlowup B inferInstance I
      let π : Y ⟶ Spec (CommRingCat.of B) :=
        @ReesGrading.Construction.affineBlowupToSpec B inferInstance I
      let fSpec : Spec (CommRingCat.of B) ⟶ ambientNewtonSpace := Spec.map (CommRingCat.ofHom f)
      let gSpec : Spec (CommRingCat.of B) ⟶ ambientNewtonSpace := Spec.map (CommRingCat.ofHom g)
      ∃ (a : Y ⟶ M.globalModel) (b : Y ⟶ witnessNewtonScheme),
        IsPullback a π M.toBase (gSpec ≫ witnessFiniteAffineEmbedding) ∧
        IsPullback b π witnessNewtonToAmbient fSpec := by
  obtain ⟨d,a,b,ha,hb,_,_,_,_⟩ := witnessCompactModification_commonNewton_etale h₀ h₁ hA hdet D j hD
  exact ⟨d,a,b,ha,hb⟩

#print axioms witnessCompactModification_commonNewton_etale
#print axioms witnessCompactModification_commonNewton

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
