import MumfordUpstream.CubicWitnessCenterSeparation

/-! An actual common étale chart for the original compact equation
and each corrected Newton equation. The two-center ideal becomes the
local monomial ideal after separating the other point. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory MvPolynomial
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section
set_option maxHeartbeats 6200000
set_option maxRecDepth 10000
universe u

variable (h₀ : (witnessRows ℂ).entries 0 2 ≠ 0) (h₁ : (witnessRows ℂ).entries 1 2 ≠ 0)
  (hA : (coefficients (witnessRows ℂ) 8).a5Base ≠ 0)
  (hdet : sectionChartEvaluation (witnessRows ℂ) 8 h₀ h₁ hA sectionFrameDeterminant ≠ 0)
  (D : Fin 2 → Fin 4 → BranchPolynomial ℂ) (j : Fin 2)

private def separatedCenterParameter (d : NewtonAmbientRing) : CorrectionCenterRing (D j) d :=
  correctionCenterMap (D j) d
    (newtonCorrection (D j) (witnessFramePolynomialEquiv h₀ h₁ hA hdet j (oppositeCenterParameter j)))

abbrev WitnessCommonCenterRing (d : NewtonAmbientRing) :=
  Localization.Away (separatedCenterParameter h₀ h₁ hA hdet D j d)

def witnessNormalizedEtaleMap (d : NewtonAmbientRing) :
    NewtonAmbientRing →+* WitnessCommonCenterRing h₀ h₁ hA hdet D j d :=
  (algebraMap (CorrectionCenterRing (D j) d) (WitnessCommonCenterRing h₀ h₁ hA hdet D j d)).comp
    (correctionCenterMap (D j) d)

def witnessOriginalEtaleMap (d : NewtonAmbientRing) :
    NewtonAmbientRing →+* WitnessCommonCenterRing h₀ h₁ hA hdet D j d :=
  ((witnessNormalizedEtaleMap h₀ h₁ hA hdet D j d).comp (newtonCorrection (D j)).toRingHom).comp
    (witnessFramePolynomialEquiv h₀ h₁ hA hdet j).toRingHom

private theorem etale_comp {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    (f : R →+* A) (g : A →+* B) (hf : f.Etale) (hg : g.Etale) :
    (g.comp f).Etale :=
  RingHom.Etale.stableUnderComposition f g hf hg

theorem witnessCenter_commonEtale (hD : ∀ j i, (D j i).IsHomogeneous 2) :
    ∃ d : NewtonAmbientRing,
      let f : NewtonAmbientRing →+* WitnessCommonCenterRing h₀ h₁ hA hdet D j d :=
        witnessNormalizedEtaleMap h₀ h₁ hA hdet D j d
      let g : NewtonAmbientRing →+* WitnessCommonCenterRing h₀ h₁ hA hdet D j d :=
        witnessOriginalEtaleMap h₀ h₁ hA hdet D j d
      RingHom.Etale (R := NewtonAmbientRing) (S := WitnessCommonCenterRing h₀ h₁ hA hdet D j d) f ∧
      RingHom.Etale (R := NewtonAmbientRing) (S := WitnessCommonCenterRing h₀ h₁ hA hdet D j d) g ∧
      (witnessAffineCenterUnion h₀ h₁ hA hdet D).map g = ampleMonomialIdeal.map f ∧
      ∃ point : WitnessCommonCenterRing h₀ h₁ hA hdet D j d →+* ℂ, point.comp f = eval (0 : Fin 5 → ℂ) := by
  obtain ⟨d,hd,hf₀,hg₀,hI,p,hp⟩ := correctionCenter_neighborhood (D j) (hD j)
  let A := CorrectionCenterRing (D j) d
  let B := WitnessCommonCenterRing h₀ h₁ hA hdet D j d
  let s := separatedCenterParameter h₀ h₁ hA hdet D j d
  let f₀ : NewtonAmbientRing →+* A := correctionCenterMap (D j) d
  let f₁ : A →+* B := algebraMap A B
  let φ := (newtonCorrection (D j)).toRingHom
  let e := (witnessFramePolynomialEquiv h₀ h₁ hA hdet j).toRingHom
  let f := witnessNormalizedEtaleMap h₀ h₁ hA hdet D j d
  let g := witnessOriginalEtaleMap h₀ h₁ hA hdet D j d
  have hf₁ : RingHom.Etale (R := A) (S := B) f₁ := (RingHom.etale_algebraMap (R := A) (S := B)).mpr
    (Algebra.Etale.of_isLocalizationAway s)
  have hf : RingHom.Etale (R := NewtonAmbientRing) (S := B) f := by
    change RingHom.Etale (R := NewtonAmbientRing) (S := B) (f₁.comp f₀)
    exact etale_comp (R := NewtonAmbientRing) (A := A) (B := B) f₀ f₁ hf₀ hf₁
  have he : RingHom.Etale (R := NewtonAmbientRing) (S := NewtonAmbientRing) e :=
    RingHom.Etale.of_bijective (witnessFramePolynomialEquiv h₀ h₁ hA hdet j).bijective
  have hg : RingHom.Etale (R := NewtonAmbientRing) (S := B) g := by
    change RingHom.Etale (R := NewtonAmbientRing) (S := B) ((f₁.comp (f₀.comp φ)).comp e)
    refine etale_comp (R := NewtonAmbientRing) (A := NewtonAmbientRing) (B := B) e _ he ?_
    exact etale_comp (R := NewtonAmbientRing) (A := A) (B := B) (f₀.comp φ) f₁ hg₀ hf₁
  have hUnit : IsUnit (g (oppositeCenterParameter j)) := by
    change IsUnit (f₁ s)
    exact IsLocalization.Away.algebraMap_isUnit (S := B) s
  have hUnion : (witnessAffineCenterUnion h₀ h₁ hA hdet D).map g = ampleMonomialIdeal.map f := by
    rw [witnessAffineCenterUnion_map h₀ h₁ hA hdet D hD j (S := B) g hUnit]
    change (witnessAffineCenter h₀ h₁ hA hdet j (D j)).map ((f₁.comp (f₀.comp φ)).comp e) =
      ampleMonomialIdeal.map (f₁.comp f₀)
    rw [← Ideal.map_map, witnessAffineCenter_map]
    simpa only [Ideal.map_map] using congrArg (Ideal.map f₁) hI
  have hEvalCorrection (P : NewtonAmbientRing) : eval (0 : Fin 5 → ℂ) (φ P) = eval (0 : Fin 5 → ℂ) P := by
    have hT := quadraticSubstitution_sub_mem (newtonCorrectionVector (D j))
      (newtonCorrectionVector_quadratic (D j) (hD j)) P
    have hh : φ P - P ∈ newtonOriginIdeal := Ideal.pow_le_self (by decide : 2 ≠ 0) hT
    rw [newtonOriginIdeal_eq_ker_eval,RingHom.mem_ker,map_sub,sub_eq_zero] at hh
    exact hh
  have hEvalS : p s ≠ 0 := by
    change p (f₀ (φ (e (oppositeCenterParameter j)))) ≠ 0
    have hP (x : NewtonAmbientRing) : p (f₀ x) = eval (0 : Fin 5 → ℂ) x := DFunLike.congr_fun hp x
    rw [hP,hEvalCorrection]
    change eval 0 (witnessFramePolynomialEquiv h₀ h₁ hA hdet j (oppositeCenterParameter j)) ≠ 0
    rw [witnessFramePolynomialEquiv,eval_affineFramePolynomialEquiv,map_zero,add_zero]
    exact oppositeCenterParameter_eval_own j
  let point : B →+* ℂ := IsLocalization.Away.lift (S := B) (g := p) s (isUnit_iff_ne_zero.mpr hEvalS)
  refine ⟨d,hf,hg,hUnion,point,?_⟩
  change point.comp (f₁.comp f₀) = _
  rw [← RingHom.comp_assoc, show point.comp f₁ = p from IsLocalization.Away.lift_comp _ _]
  exact hp

#print axioms witnessCenter_commonEtale

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
