import MumfordUpstream.CubicRelativeAmbient
import MumfordUpstream.CubicRelativeToricBlowup
import MumfordUpstream.CubicWitnessNewtonChartEquations
import Mumford.CubicToricBlowupProper
import MumfordUpstream.CubicRelativeExceptionalOpen

/-! All 29 polynomial toric charts persist scheme-theoretically over the parameter algebra. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Mumford.Cubic.Toric
open OAI.AlgebraicGeometry.Resolution.Blowups
open MumfordUpstream.CubicAmbientTopology

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable (R : Type) [CommRing R] [Algebra ℂ R]

private abbrev b := Spec.map (CommRingCat.ofHom (algebraMap ℂ R))
private abbrev c := Spec.map (CommRingCat.ofHom (algebraMap ℂ NewtonAmbientRing))
private abbrev aMap := MvPolynomial.map (σ := Fin 5) (algebraMap ℂ R)
private abbrev aSpec := Spec.map (CommRingCat.ofHom (aMap R))
private abbrev p := Spec.map (CommRingCat.ofHom (C : R →+* MvPolynomial (Fin 5) R))
private abbrev w := witnessNewtonToAmbient ≫ c

abbrev cubicRelativeToricScheme := pullback w (b R)

def relativeToricPolynomialChart (a : Fin 29) : Spec (CommRingCat.of (MvPolynomial (Fin 5) R)) ⟶ cubicRelativeToricScheme R :=
  pullback.lift (aSpec R ≫ witnessNewtonPolynomialChart a) (p R) (by
    change (aSpec R ≫ witnessNewtonPolynomialChart a) ≫ (witnessNewtonToAmbient ≫ c) = _
    rw [Category.assoc,← Category.assoc (witnessNewtonPolynomialChart a),witnessNewtonPolynomialChart_structure]
    exact (affinePolynomialCoefficient_isPullback (Fin 5) (algebraMap ℂ R)).w)

theorem relativeToricPolynomialChart_isPullback (a : Fin 29) :
    IsPullback (aSpec R) (relativeToricPolynomialChart R a) (witnessNewtonPolynomialChart a) (pullback.fst w (b R)) := by
  have h : IsPullback (aSpec R) (p R) (witnessNewtonPolynomialChart a ≫ w) (b R) := by
    change IsPullback _ _ (witnessNewtonPolynomialChart a ≫ (witnessNewtonToAmbient ≫ c)) _
    rw [← Category.assoc,witnessNewtonPolynomialChart_structure]
    exact affinePolynomialCoefficient_isPullback (Fin 5) (algebraMap ℂ R)
  have hS : relativeToricPolynomialChart R a ≫ pullback.snd w (b R) = p R := pullback.lift_snd _ _ _
  rw [← hS] at h
  exact h.of_bot (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _)

instance (a : Fin 29) : IsOpenImmersion (relativeToricPolynomialChart R a) :=
  MorphismProperty.of_isPullback (relativeToricPolynomialChart_isPullback R a) inferInstance

private theorem fixedToricPolynomialChart_covers (w : witnessNewtonScheme) :
    ∃ a : Fin 29, w ∈ Set.range (witnessNewtonPolynomialChart a) := by
  obtain ⟨a,x,h⟩ := witnessNewton_maximal_surjective w
  let E := Scheme.Spec.mapIso (actualNewtonChartPolynomialEquiv a).toCommRingCatIso.op
  refine ⟨a,E.inv x,?_⟩
  change ((E.inv ≫ (E.hom ≫ witnessNewtonFaceOpen (maximalFace a))) x) = w
  rw [Iso.inv_hom_id_assoc]
  exact h

theorem relativeToricPolynomialChart_cover : (⨆ a, (relativeToricPolynomialChart R a).opensRange) = ⊤ := by
  let π := pullback.fst w (b R)
  have h (a : Fin 29) : (relativeToricPolynomialChart R a).opensRange = π ⁻¹ᵁ (witnessNewtonPolynomialChart a).opensRange := by
    simpa only [Scheme.Hom.preimage_top,Scheme.Hom.image_top_eq_opensRange] using
      IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback (relativeToricPolynomialChart_isPullback R a)
        (⊤ : (Spec (CommRingCat.of (MvPolynomial (Fin 5) ℂ))).Opens)
  have hW : (⨆ a, (witnessNewtonPolynomialChart a).opensRange) = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨a,hy⟩ := fixedToricPolynomialChart_covers y
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨a,hy⟩
  simp only [h,← Scheme.Hom.preimage_iSup,hW,Scheme.Hom.preimage_top]

def relativeToricToAffine : cubicRelativeToricScheme R ⟶ Spec (CommRingCat.of (MvPolynomial (Fin 5) R)) :=
  (affinePolynomialCoefficient_isPullback (Fin 5) (algebraMap ℂ R)).lift
    (pullback.fst w (b R) ≫ witnessNewtonToAmbient) (pullback.snd w (b R)) (by
      rw [Category.assoc]
      exact pullback.condition)

def relativeToricBlowupCartesian :
    Σ' f : ReesGrading.Construction.affineBlowup (relativeAmpleMonomialIdeal R) ⟶ witnessNewtonScheme,
      IsPullback f (ReesGrading.Construction.affineBlowupToSpec (relativeAmpleMonomialIdeal R)) witnessNewtonToAmbient (aSpec R) := by
  rw [← relativeAmpleIdeal_is_baseChange R]
  have h := relativeAmpleBlowup_cartesian R
  let I := ampleMonomialIdeal.map (aMap R)
  let g := ReesMap.Construction.affineBlowupMap ampleMonomialIdeal (aMap R)
  let π := ReesGrading.Construction.affineBlowupToSpec I
  have h' : IsPullback (g ≫ witnessNewtonBlowupIso.inv) π witnessNewtonToAmbient (aSpec R) := by
    refine h.of_iso (Iso.refl _) witnessNewtonBlowupIso.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp only [Iso.refl_hom,Category.id_comp,Iso.symm_hom]
      rfl
    · simp only [Iso.refl_hom,Category.comp_id,Category.id_comp]
      rfl
    · change ampleBlowupStructure ≫ 𝟙 _ = witnessNewtonBlowupIso.inv ≫ witnessNewtonToAmbient
      rw [Category.comp_id,← witnessNewtonBlowup_base,Iso.inv_hom_id_assoc]
    · simp
  exact ⟨_,h'⟩

/-- The base-changed glued toric model is the actual relative monomial blowup. -/
def relativeToricBlowupIso : ReesGrading.Construction.affineBlowup (relativeAmpleMonomialIdeal R) ≅ cubicRelativeToricScheme R :=
  ((relativeToricBlowupCartesian R).2.paste_vert (affinePolynomialCoefficient_isPullback (Fin 5) (algebraMap ℂ R))).isoPullback

theorem relativeToricBlowupIso_toAffine :
    (relativeToricBlowupIso R).hom ≫ relativeToricToAffine R = ReesGrading.Construction.affineBlowupToSpec (relativeAmpleMonomialIdeal R) := by
  let H := affinePolynomialCoefficient_isPullback (Fin 5) (algebraMap ℂ R)
  let h := (relativeToricBlowupCartesian R).2
  let K := h.paste_vert H
  apply H.hom_ext
  · rw [Category.assoc,relativeToricToAffine,IsPullback.lift_fst,← Category.assoc]
    change (K.isoPullback.hom ≫ pullback.fst _ _) ≫ witnessNewtonToAmbient = _
    rw [K.isoPullback_hom_fst]
    exact h.w
  · rw [Category.assoc,relativeToricToAffine,IsPullback.lift_snd]
    exact K.isoPullback_hom_snd

private theorem toricBaseMap_natural (a : Fin 29) : (aMap R).comp (chartToNewtonBaseRing a) =
    (relativeToricBaseMap (A := R) a).toRingHom.comp (aMap R) := by
  apply MvPolynomial.ringHom_ext
  · intro c₀
    have hc : chartToNewtonBaseRing a (MvPolynomial.C c₀) = MvPolynomial.C c₀ := by
      change AddMonoidAlgebra.mapDomainRingEquiv ℂ (maximalExponentEquiv a)
        (AddMonoidAlgebra.mapDomainRingHom ℂ (positiveCharacterInFace a Finset.univ)
          (AddMonoidAlgebra.single 0 c₀)) = _
      simp only [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single, map_zero]
      change AddMonoidAlgebra.mapDomain (maximalExponentEquiv a) (AddMonoidAlgebra.single 0 c₀) = _
      rw [AddMonoidAlgebra.mapDomain_single,map_zero]
      rfl
    change (aMap R) (chartToNewtonBaseRing a (MvPolynomial.C c₀)) = relativeToricBaseMap (A := R) a ((aMap R) (MvPolynomial.C c₀))
    rw [hc,MvPolynomial.map_C,relativeToricBaseMap,aeval_C]
    rfl
  · intro j
    change (MvPolynomial.map (algebraMap ℂ R)) (chartToNewtonBaseRing a (MvPolynomial.X j)) =
      relativeToricBaseMap (A := R) a ((MvPolynomial.map (algebraMap ℂ R)) (MvPolynomial.X j))
    change (MvPolynomial.map (algebraMap ℂ R)) ((chartPolynomialEquiv a) (chartPullbackRing a Finset.univ (MvPolynomial.X j))) = _
    rw [chartPullbackRing_X,MvPolynomial.map_X,relativeToricBaseMap,aeval_X]
    rw [monomialCoordinate,MvPolynomial.map_monomial,map_one,MvPolynomial.prod_X_pow]
    apply congrArg (fun d : Fin 5 →₀ ℕ => monomial d (1 : R))
    ext i
    simp [Finsupp.indicator_apply]

theorem relativeToricPolynomialChart_toAffine (a : Fin 29) :
    relativeToricPolynomialChart R a ≫ relativeToricToAffine R =
      Spec.map (CommRingCat.ofHom (relativeToricBaseMap (A := R) a).toRingHom) := by
  let H := affinePolynomialCoefficient_isPullback (Fin 5) (algebraMap ℂ R)
  apply H.hom_ext
  · rw [Category.assoc,relativeToricToAffine,IsPullback.lift_fst,← Category.assoc,← (relativeToricPolynomialChart_isPullback R a).w,
      Category.assoc,witnessNewtonPolynomialChart_toAmbient,← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp,toricBaseMap_natural]
  · have hs : relativeToricPolynomialChart R a ≫ pullback.snd w (b R) = p R := pullback.lift_snd _ _ _
    rw [Category.assoc,relativeToricToAffine,IsPullback.lift_snd,hs]
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
    exact congrArg (fun f : R →+* MvPolynomial (Fin 5) R => Spec.map (CommRingCat.ofHom f))
      (relativeToricBaseMap (A := R) a).comp_algebraMap.symm

#print axioms relativeToricPolynomialChart_isPullback
#print axioms relativeToricPolynomialChart_cover
#print axioms relativeToricBlowupIso
#print axioms relativeToricBlowupIso_toAffine
#print axioms relativeToricPolynomialChart_toAffine

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
