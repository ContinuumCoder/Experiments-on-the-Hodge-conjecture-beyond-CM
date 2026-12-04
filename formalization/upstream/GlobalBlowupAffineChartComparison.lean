import MumfordUpstream.AffineSchemeImageFlatBaseChange
import OAI.AlgebraicGeometry.Resolution.Blowups.GlobalBlowup.OpenMap

/-! A prescribed affine chart of the base recognizes the actual
global Rees blowup from its local quotient ideal. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory Limits
open OAI.AlgebraicGeometry.Resolution.Blowups
open GlobalBlowup.OpenMap.Construction GlobalBlowup.MapGluing.Construction
open GlobalBlowup.Data.Construction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

theorem globalBlowup_specChart_of_comap_ker
    {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    (j : Spec (.of R) ⟶ X) [IsOpenImmersion j] (I : X.IdealSheafData) (hI : I ≠ ⊥)
    (J : Ideal R) (hJ : I.comap j = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).ker) :
    ∃ a : ReesGrading.Construction.affineBlowup J ⟶ globalBlowup I hI,
      IsPullback a (ReesGrading.Construction.affineBlowupToSpec J) (globalBlowupToBase I hI) j := by
  let U : (Spec (.of R)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let V := openImageAffine j U
  let e := (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv
  let E := (openImageSectionEquiv j U).trans e
  let G := globalBlowupToBase I hI
  let A := globalBlowupChart I hI V
  have hMap : (I.ideal V).map E.toRingHom = J := by
    change (I.ideal V).map (e.toRingHom.comp (openImageSectionEquiv j U).toRingHom) = _
    rw [← Ideal.map_map, openImageSectionEquiv_ideal j I U, hJ, Scheme.Hom.ker_apply]
    change (RingHom.ker (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))).appTop.hom).map e.toRingHom = _
    rw [specMapKerTop, Ideal.mk_ker]
    change (J.comap e.toRingHom).map e.toRingHom = J
    exact Ideal.map_comap_of_surjective e.toRingHom e.surjective J
  let u := Blowup.Functor.Construction.affineBlowupMapTo (I.ideal V) J E.toRingHom hMap
  let : IsIso u := Blowup.Equivalence.Construction.affineBlowupMapTo_isIso_of_equiv (I.ideal V) J E hMap
  let a := u ≫ A
  have hE : Spec.map (CommRingCat.ofHom E.toRingHom) ≫ V.2.fromSpec = j := by
    have hU : Spec.map (Scheme.ΓSpecIso (.of R)).hom ≫ U.2.fromSpec = 𝟙 _ := by
      change Spec.map (Scheme.ΓSpecIso (.of R)).hom ≫ (isAffineOpen_top _).fromSpec = _
      rw [IsAffineOpen.fromSpec_top, ← Scheme.isoSpec_Spec_hom, Iso.hom_inv_id]
    change Spec.map (CommRingCat.ofHom ((openImageSectionEquiv j U).trans e).toRingHom) ≫ V.2.fromSpec = _
    rw [RingEquiv.toRingHom_trans, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
      openImageSectionEquiv_over j U, ← Category.assoc]
    change (Spec.map (Scheme.ΓSpecIso (.of R)).hom ≫ U.2.fromSpec) ≫ j = _
    rw [hU, Category.id_comp]
  have ha : a ≫ G = ReesGrading.Construction.affineBlowupToSpec J ≫ j := by
    change (u ≫ A) ≫ G = _
    rw [Category.assoc, globalBlowupChart_over, ← Category.assoc,
      Blowup.Functor.Construction.affineBlowupMapTo_over, Category.assoc, hE]
  let : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion (u ≫ A))
  have hRange : a.opensRange = G ⁻¹ᵁ j.opensRange := by
    change (u ≫ A).opensRange = _
    rw [Scheme.Hom.opensRange_comp_of_isIso, globalBlowupChart_opensRange]
    have hV : V.val = j.opensRange := Scheme.Hom.image_top_eq_opensRange j
    rw [hV]
  exact ⟨a,(IsOpenImmersion.isPullback _ _ _ _ ha hRange.symm).flip⟩

#print axioms globalBlowup_specChart_of_comap_ker

end

end MumfordUpstream
