import Mumford.CubicToricCoefficientClosed

/-! Actual section rings of the affine face opens, with their
restriction and quotient maps. -/

namespace Mumford.Cubic.Toric

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable section
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false

abbrev openFace (S : NewtonFace) : witnessNewtonScheme.Opens :=
  (witnessNewtonFaceOpen S).opensRange

abbrev openCoefficientFace (k : Fin 5) (S : NewtonFace) : (witnessCoefficientSubscheme k).Opens :=
  (colimit.ι (coefficientFaceScheme k) S).opensRange

theorem openFace_le {S T : NewtonFace} (h : S ≤ T) : openFace S ≤ openFace T := by
  rintro _ ⟨x,rfl⟩
  refine ⟨newtonFaceScheme.map (homOfLE h) x,?_⟩
  rw [← Scheme.Hom.comp_apply,witnessNewtonFaceOpen_comp]

theorem preimage_openFace (k : Fin 5) (S : NewtonFace) :
    (witnessCoefficientImmersion k) ⁻¹ᵁ openFace S = openCoefficientFace k S := by
  apply TopologicalSpace.Opens.ext
  exact (witnessCoefficient_preimage_face k S).symm

private theorem openImmersion_preimage_range_top {X Y : Scheme}
    (f : X ⟶ Y) [IsOpenImmersion f] : f ⁻¹ᵁ f.opensRange = ⊤ := by
  rw [← f.image_top_eq_opensRange,f.preimage_image_eq]

private theorem ΓIsoTop_inv_appLE {X Y : Scheme} (f : X ⟶ Y) [IsOpenImmersion f] :
    (IsOpenImmersion.ΓIsoTop f).inv =
      f.appLE f.opensRange ⊤ (openImmersion_preimage_range_top f).ge := by
  simp only [IsOpenImmersion.ΓIsoTop,Iso.trans_inv,Functor.mapIso_inv,Iso.symm_inv,
    Scheme.Hom.appIso_hom',Iso.op_inv,eqToIso.inv,eqToHom_op,Scheme.Hom.map_appLE]

def faceSectionRingIso (S : NewtonFace) :
    Γ(witnessNewtonScheme, openFace S) ≅ CommRingCat.of (NewtonFaceRing S) :=
  (IsOpenImmersion.ΓIsoTop (witnessNewtonFaceOpen S)).symm ≪≫ Scheme.ΓSpecIso _

private def coefficientFaceAppLE (k : Fin 5) (S : NewtonFace) :
    Γ(witnessCoefficientSubscheme k, (witnessCoefficientImmersion k) ⁻¹ᵁ openFace S) ⟶
      Γ((coefficientFaceScheme k).obj S, ⊤) :=
  (colimit.ι (coefficientFaceScheme k) S).appLE ((witnessCoefficientImmersion k) ⁻¹ᵁ openFace S) ⊤
    (by rw [preimage_openFace]; exact (openImmersion_preimage_range_top _).ge)

private instance coefficient_face_appLE_iso (k : Fin 5) (S : NewtonFace) :
    IsIso (coefficientFaceAppLE k S) := by
  let f := colimit.ι (coefficientFaceScheme k) S
  let U := (witnessCoefficientImmersion k) ⁻¹ᵁ openFace S
  have hIso (V : (witnessCoefficientSubscheme k).Opens) (hV : V = f.opensRange)
      (h : (⊤ : ((coefficientFaceScheme k).obj S).Opens) ≤ f ⁻¹ᵁ V) : IsIso (f.appLE V ⊤ h) := by
    subst V
    rw [← ΓIsoTop_inv_appLE]
    infer_instance
  exact hIso U (preimage_openFace k S) _

def coefficientFaceSectionRingIso (k : Fin 5) (S : NewtonFace) :
    Γ(witnessCoefficientSubscheme k, (witnessCoefficientImmersion k) ⁻¹ᵁ openFace S) ≅
      CommRingCat.of (CoefficientQuotient S k) :=
  asIso (coefficientFaceAppLE k S) ≪≫ Scheme.ΓSpecIso _

theorem faceSectionRingIso_hom (S : NewtonFace) :
    (faceSectionRingIso S).hom =
      (witnessNewtonFaceOpen S).appLE (openFace S) ⊤
        (openImmersion_preimage_range_top (witnessNewtonFaceOpen S)).ge ≫
      (Scheme.ΓSpecIso (CommRingCat.of (NewtonFaceRing S))).hom := by
  rw [faceSectionRingIso,Iso.trans_hom,Iso.symm_hom,ΓIsoTop_inv_appLE]
  rfl

theorem coefficientFaceSectionRingIso_hom (k : Fin 5) (S : NewtonFace) :
    (coefficientFaceSectionRingIso k S).hom =
      (colimit.ι (coefficientFaceScheme k) S).appLE ((witnessCoefficientImmersion k) ⁻¹ᵁ openFace S) ⊤
        (by rw [preimage_openFace]; exact (openImmersion_preimage_range_top _).ge) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (CoefficientQuotient S k))).hom := by
  rfl

theorem faceSectionRingIso_restrict {S T : NewtonFace} (h : S ≤ T) :
    witnessNewtonScheme.presheaf.map (homOfLE (openFace_le h)).op ≫ (faceSectionRingIso S).hom =
      (faceSectionRingIso T).hom ≫ CommRingCat.ofHom (rayRingRestriction h) := by
  rw [faceSectionRingIso_hom,faceSectionRingIso_hom,← Category.assoc,Scheme.Hom.map_appLE,
    Category.assoc,← Scheme.ΓSpecIso_naturality,← Category.assoc]
  change _ = ((witnessNewtonFaceOpen T).appLE _ ⊤ _ ≫ (newtonFaceScheme.map (homOfLE h)).appTop) ≫ _
  rw [Scheme.Hom.appTop,Scheme.Hom.app_eq_appLE,Scheme.Hom.appLE_comp_appLE]
  simp only [witnessNewtonFaceOpen_comp]
  rfl

theorem coefficientFaceSectionRingIso_quotient (k : Fin 5) (S : NewtonFace) :
    (witnessCoefficientImmersion k).app (openFace S) ≫ (coefficientFaceSectionRingIso k S).hom =
      (faceSectionRingIso S).hom ≫ CommRingCat.ofHom (Ideal.Quotient.mk (toricCoefficientIdeal S k)) := by
  rw [coefficientFaceSectionRingIso_hom,faceSectionRingIso_hom,← Category.assoc,
    ← Scheme.Hom.comp_appLE,Category.assoc,← Scheme.ΓSpecIso_naturality,← Category.assoc]
  change _ = ((witnessNewtonFaceOpen S).appLE _ ⊤ _ ≫ (coefficientFaceSpecMap k S).appTop) ≫ _
  rw [Scheme.Hom.appTop,Scheme.Hom.app_eq_appLE,Scheme.Hom.appLE_comp_appLE]
  simp only [witnessCoefficientImmersion_chart]
  rfl

#print axioms faceSectionRingIso_restrict
#print axioms coefficientFaceSectionRingIso_quotient

end
end Mumford.Cubic.Toric
