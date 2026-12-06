import MumfordUpstream.CubicRelativeCorrectedAmbient

/-! An étale neighborhood of either section separates the second center and compares the actual blowups. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory MvPolynomial
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7900000
set_option maxRecDepth 7600

variable {R : Type} [CommRing R] [Nontrivial R]

private abbrev P := RelativeNewtonCoordinates R

private theorem map_inf_when_other_maps_top {A B : Type*} [CommRing A] [CommRing B]
    (I J : Ideal A) (f : A →+* B) (h : J.map f = ⊤) : (I ⊓ J).map f = I.map f := by
  apply le_antisymm (Ideal.map_mono inf_le_left)
  have hm := Ideal.map_mono (f := f) (le_inf Ideal.mul_le_left Ideal.mul_le_right : I*J ≤ I ⊓ J)
  rwa [Ideal.map_mul,h,← Ideal.one_eq_top,mul_one] at hm

/-- Through the entire chosen section the corrected toric center agrees
with the union ideal of the two original sections after a common étale pullback. -/
theorem relativeFramedCenters_commonEtale
    (e : Fin 2 → P (R := R) ≃ₐ[R] P (R := R)) (p : Fin 2 → Fin 5 → R)
    (he : ∀ j, (eval 0).comp (e j).toRingHom = eval (p j))
    (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ j i, (D j i).IsHomogeneous 2)
    (j : Fin 2) (x : P (R := R)) (hOther : eval (p (1-j)) x = 0) (hOwn : IsUnit (eval (p j) x)) :
    let J := fun i : Fin 2 => relativeFramedCenter (e i) (D i)
    ∃ (B : CommRingCat.{0}) (f g : P (R := R) →+* B) (point : B →+* R),
      f.Etale ∧ g.Etale ∧ (J 0 ⊓ J 1).map g = (relativeAmpleMonomialIdeal R).map f ∧
      point.comp f = eval 0 ∧ point.comp g = eval (p j) ∧
      g = (f.comp (quadraticSubstitution (relativeNewtonCorrectionVector (D j))).toRingHom).comp (e j).toRingHom := by
  let J : Fin 2 → Ideal (P (R := R)) := fun i => relativeFramedCenter (e i) (D i)
  let U := relativeNewtonCorrectionVector (D j)
  let φ := (quadraticSubstitution U).toRingHom
  let K := (relativeAmpleMonomialIdeal R).comap φ
  obtain ⟨d,_,hf,hg,hI,point,hPoint⟩ := relativeNewtonCenters_commonEtale (D j) (hD j)
  let L := RelativeCorrectionCenterRing U d
  let t : P (R := R) →+* L := relativeCorrectionCenterMap U d
  let s : P (R := R) →+* L := (t.comp φ).comp (e j).toRingHom
  have hs : s.Etale := RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective (e j).bijective) hg
  have hSubst : (eval (0 : Fin 5 → R)).comp φ = eval (0 : Fin 5 → R) :=
    quadraticSubstitution_eval_origin U (relativeNewtonCorrectionVector_quadratic (D j) (hD j))
  have hPoint' : point.comp s = eval (p j) := by
    change point.comp ((t.comp φ).comp (e j).toRingHom) = _
    rw [← RingHom.comp_assoc,← RingHom.comp_assoc,hPoint,hSubst,he]
  let w : L := s x
  let l : L →+* Localization.Away w := algebraMap L (Localization.Away w)
  have hl : RingHom.Etale (R := L) (S := Localization.Away w) l :=
    (RingHom.etale_algebraMap (R := L) (S := Localization.Away w)).mpr (Algebra.Etale.of_isLocalizationAway w)
  let f : P (R := R) →+* Localization.Away w := l.comp t
  let g : P (R := R) →+* Localization.Away w := l.comp s
  have hf' : RingHom.Etale (R := P (R := R)) (S := Localization.Away w) f := by
    change RingHom.Etale (R := P (R := R)) (S := Localization.Away w) (l.comp t)
    exact @RingHom.Etale.stableUnderComposition (P (R := R)) L (Localization.Away w) _ _ _ t l hf hl
  have hg' : RingHom.Etale (R := P (R := R)) (S := Localization.Away w) g := by
    change RingHom.Etale (R := P (R := R)) (S := Localization.Away w) (l.comp s)
    exact @RingHom.Etale.stableUnderComposition (P (R := R)) L (Localization.Away w) _ _ _ s l hs hl
  have hEval : point w = eval (p j) x := DFunLike.congr_fun hPoint' x
  have hUnit : IsUnit (point w) := hEval.symm ▸ hOwn
  let point' : Localization.Away w →+* R := IsLocalization.Away.lift (S := Localization.Away w) w hUnit
  have hPoint'' : point'.comp l = point := IsLocalization.Away.lift_comp (S := Localization.Away w) w hUnit
  refine ⟨CommRingCat.of (Localization.Away w),f,g,point',hf',hg',?_,?_,?_,?_⟩
  · have hLocal : (J j).map s = (relativeAmpleMonomialIdeal R).map t := by
      have hc : (K.comap (e j).toRingHom).map (e j).toRingHom = K :=
        Ideal.map_comap_of_surjective (e j).toRingHom (e j).surjective K
      change (K.comap (e j).toRingHom).map ((t.comp φ).comp (e j).toRingHom) = _
      rw [← Ideal.map_map,hc]
      exact hI
    have hOtherTop : (J (1-j)).map g = ⊤ := by
      have hX : x ∈ RingHom.ker (eval (p (1-j))) := RingHom.mem_ker.mpr hOther
      have hPow : x^90 ∈ J (1-j) := (relativeFramedCenter_bounds (e (1-j)) (p (1-j)) (he (1-j))
        (D (1-j)) (hD (1-j))).1 (Ideal.pow_mem_pow hX 90)
      have hp := Ideal.mem_map_of_mem g hPow
      rw [map_pow] at hp
      exact Ideal.eq_top_of_isUnit_mem _ hp ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away w) w).pow 90)
    have hUnion : J 0 ⊓ J 1 = J j ⊓ J (1-j) := by
      fin_cases j
      · rfl
      · exact inf_comm _ _
    have hErase : (J j ⊓ J (1-j)).map g = (J j).map g := by
      apply le_antisymm (Ideal.map_mono inf_le_left)
      have hSub : J j * J (1-j) ≤ J j ⊓ J (1-j) := le_inf Ideal.mul_le_left Ideal.mul_le_right
      have hSub' : (J j * J (1-j)).map g ≤ (J j ⊓ J (1-j)).map g := Ideal.map_mono hSub
      have hProd : (J j * J (1-j)).map g = (J j).map g * (J (1-j)).map g := Ideal.map_mul g _ _
      intro y hy
      apply hSub'
      rw [hProd]
      have hOne : (1 : Localization.Away w) ∈ (J (1-j)).map g := by
        rw [hOtherTop]
        exact Submodule.mem_top
      exact (mul_one y) ▸ Ideal.mul_mem_mul hy hOne
    calc
      (J 0 ⊓ J 1).map g = (J j).map g := by rw [hUnion]; exact hErase
      _ = ((J j).map s).map l := (Ideal.map_map s l).symm
      _ = ((relativeAmpleMonomialIdeal R).map t).map l := congrArg (Ideal.map l) hLocal
      _ = (relativeAmpleMonomialIdeal R).map f := Ideal.map_map t l
  · change point'.comp (l.comp t) = _
    rw [← RingHom.comp_assoc,hPoint'',hPoint]
  · change point'.comp (l.comp s) = _
    rw [← RingHom.comp_assoc,hPoint'',hPoint']
  · change l.comp ((t.comp φ).comp (e j).toRingHom) = ((l.comp t).comp φ).comp (e j).toRingHom
    exact RingHom.ext (fun _ => rfl)

#print axioms relativeFramedCenters_commonEtale

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
