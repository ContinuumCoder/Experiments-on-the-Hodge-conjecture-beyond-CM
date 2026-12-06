import Mumford.CubicNewtonCenterEtale

/-! A base-relative étale comparison transports finite-order blowup centers through the quadratic correction. -/

namespace Mumford.Cubic.Toric

open MvPolynomial Mumford.Cubic Mumford.CubicPlaneConfiguration

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
set_option maxRecDepth 7000

variable {R : Type*} [CommRing R]

private abbrev P := MvPolynomial (Fin 5) R
private abbrev originIdeal : Ideal (P (R := R)) := idealOfVars (Fin 5) R

private theorem originIdeal_vanishes : (originIdeal (R := R)) ≤ RingHom.ker (eval (0 : Fin 5 → R)) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  simp [RingHom.mem_ker]

abbrev relativeCorrectionJacobian (D : Fin 5 → P (R := R)) :=
  polynomialGraphJacobian (Equiv.refl (Fin 5)) (quadraticSubstitution D)

abbrev RelativeCorrectionCenterRing (D : Fin 5 → P (R := R)) (d : P (R := R)) :=
  Localization.Away (algebraMap (P (R := R)) (Localization.Away (relativeCorrectionJacobian D)) d)

def relativeCorrectionCenterMap (D : Fin 5 → P (R := R)) (d : P (R := R)) :
    P (R := R) →+* RelativeCorrectionCenterRing D d :=
  (algebraMap (Localization.Away (relativeCorrectionJacobian D)) (RelativeCorrectionCenterRing D d)).comp
    (algebraMap (P (R := R)) (Localization.Away (relativeCorrectionJacobian D)))

theorem quadraticSubstitution_eval_origin (D : Fin 5 → P (R := R)) (hD : ∀ i, D i ∈ (originIdeal (R := R))^2) :
    (eval (0 : Fin 5 → R)).comp (quadraticSubstitution D).toRingHom = eval (0 : Fin 5 → R) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [quadraticSubstitution]
  · intro i
    have hi : eval (0 : Fin 5 → R) (D i) = 0 := RingHom.mem_ker.mp
      (originIdeal_vanishes (Ideal.pow_le_self (by decide : 2 ≠ 0) (hD i)))
    change eval (0 : Fin 5 → R) ((quadraticSubstitution D) (X i)) = eval (0 : Fin 5 → R) (X i)
    rw [show (quadraticSubstitution D) (X i) = X i + D i from aeval_X _ _, eval_zero]
    rw [eval_zero] at hi
    change (D i).coeff 0 = 0 at hi
    change ((X i : P (R := R)) + D i).coeff 0 = (X i : P (R := R)).coeff 0
    rw [MvPolynomial.coeff_add,hi,add_zero]

/-- The same relative étale neighborhood transports the ideal and
contains the whole origin section over the base. -/
theorem relativeCorrectionCenter_neighborhood (D : Fin 5 → P (R := R))
    (hD : ∀ i, D i ∈ (originIdeal (R := R))^2)
    (J : Ideal (P (R := R))) (n : ℕ) (hJ : (originIdeal (R := R))^n ≤ J) :
    ∃ d : P (R := R), d - 1 ∈ originIdeal ∧
      let f := relativeCorrectionCenterMap D d
      let g := f.comp (quadraticSubstitution D).toRingHom
      f.Etale ∧ g.Etale ∧ (J.comap (quadraticSubstitution D).toRingHom).map g = J.map f ∧
      ∃ sectionEval : RelativeCorrectionCenterRing D d →+* R, sectionEval.comp f = eval (0 : Fin 5 → R) := by
  let I : Ideal (P (R := R)) := originIdeal
  let φ := quadraticSubstitution D
  have ht := quadraticSubstitution_sub_mem D hD
  obtain ⟨d,hd,hMap⟩ := tangentOrigin_on_open I φ.toRingHom ht (idealOfVars_fg _ _)
  let L := Localization.Away (relativeCorrectionJacobian D)
  let B := RelativeCorrectionCenterRing D d
  let f₀ := algebraMap (P (R := R)) L
  let f₁ := algebraMap L B
  let f := relativeCorrectionCenterMap D d
  let g := f.comp φ.toRingHom
  have hf₀ : f₀.Etale := (RingHom.etale_algebraMap (R := P (R := R)) (S := L)).mpr
    (Algebra.Etale.of_isLocalizationAway (relativeCorrectionJacobian D))
  have hf₁ : f₁.Etale := (RingHom.etale_algebraMap (R := L) (S := B)).mpr
    (Algebra.Etale.of_isLocalizationAway (f₀ d))
  have hf : f.Etale := RingHom.Etale.stableUnderComposition f₀ f₁ hf₀ hf₁
  have hg₀ : (f₀.comp φ.toRingHom).Etale := polynomialGraphLocal_etale _ _
  have hg : g.Etale := by
    change ((f₁.comp f₀).comp φ.toRingHom).Etale
    rw [RingHom.comp_assoc]
    exact RingHom.Etale.stableUnderComposition _ f₁ hg₀ hf₁
  have hUnit : IsUnit (f d) := IsLocalization.Away.algebraMap_isUnit (f₀ d)
  have hCenter := tangentCenter_map_comap I J φ.toRingHom ht n hJ f (hMap B f hUnit)
  have hJacobianUnit : IsUnit (eval (0 : Fin 5 → R) (relativeCorrectionJacobian D)) := by
    rw [quadraticGraphJacobian_at_origin D hD]
    exact isUnit_one.neg.pow _
  let e₀ : L →+* R := IsLocalization.Away.lift (relativeCorrectionJacobian D) hJacobianUnit
  have hd' : eval (0 : Fin 5 → R) d = 1 := by
    have h : eval (0 : Fin 5 → R) (d - 1) = 0 := RingHom.mem_ker.mp (originIdeal_vanishes hd)
    rw [eval_zero] at h ⊢
    change (d - (1 : P (R := R))).coeff 0 = 0 at h
    change d.coeff 0 = 1
    simp only [coeff_sub,coeff_one,if_pos rfl] at h
    exact sub_eq_zero.mp h
  have hUnitD : IsUnit (e₀ (f₀ d)) := by
    rw [show e₀ (f₀ d) = eval (0 : Fin 5 → R) d from IsLocalization.Away.lift_eq _ _ _,hd']
    exact isUnit_one
  let sectionEval : B →+* R := IsLocalization.Away.lift (f₀ d) hUnitD
  refine ⟨d,hd,hf,hg,hCenter,sectionEval,?_⟩
  change sectionEval.comp (f₁.comp f₀) = _
  rw [← RingHom.comp_assoc,show sectionEval.comp f₁ = e₀ from IsLocalization.Away.lift_comp _ _]
  exact IsLocalization.Away.lift_comp _ _

#print axioms relativeCorrectionCenter_neighborhood
#print axioms quadraticSubstitution_eval_origin

end
end Mumford.Cubic.Toric
