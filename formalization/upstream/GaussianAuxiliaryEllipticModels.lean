import MumfordUpstream.GaussianAuxiliaryEllipticComparison
import OAI.NumberTheory.PiExponent.Geometry.CurveGlobalMonomial

/-! The explicitly compared auxiliary function fields determine the
same proper smooth curve over the complex numbers. -/

namespace MumfordUpstream.GaussianAuxiliaryCurves

open AlgebraicGeometry CategoryTheory
open OAI.PiExponent

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private abbrev ξ := compactAuxiliaryGenericPoint
private abbrev π := compactStructureMap

private def coordinateGenericIso (A : AuxiliaryCurve) :
    Spec (.of (CurveField A)) ≅ Spec (compactCurve A).functionField :=
  Scheme.Spec.mapIso (compactFunctionFieldEquiv A).toCommRingCatIso.op

private theorem coordinateGenericIso_eq (A : AuxiliaryCurve) :
    ξ A = (coordinateGenericIso A).hom ≫ (compactCurve A).fromSpecStalk (genericPoint (compactCurve A)) := rfl

private instance auxiliaryGenericPoint_dominant (A : AuxiliaryCurve) : IsDominant (ξ A) := by
  have : IsDominant ((compactCurve A).fromSpecStalk (genericPoint (compactCurve A))) :=
    CurveStalkGluing.isDominant_fromSpecFunctionField
  rw [coordinateGenericIso_eq]
  infer_instance

/-- A map of the specified complex function fields extends across both
charts of the actual proper auxiliary normalizations. -/
theorem exists_compactAuxiliary_map_of_fieldHom (A B : AuxiliaryCurve)
    (f : CurveField B →ₐ[ℂ] CurveField A) :
    ∃ g : compactCurve A ⟶ compactCurve B,
      g ≫ π B = π A ∧ ξ A ≫ g = Spec.map (CommRingCat.ofHom f.toRingHom) ≫ ξ B := by
  let e := coordinateGenericIso A
  let a := Spec.map (CommRingCat.ofHom f.toRingHom)
  let η := e.inv ≫ a ≫ ξ B
  have hπ : a ≫ ξ B ≫ π B = ξ A ≫ π A := by
    rw [compactAuxiliaryGenericPoint_over_base,compactAuxiliaryGenericPoint_over_base,
      ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext f.commutes
  have hη : η ≫ π B = (compactCurve A).fromSpecStalk (genericPoint (compactCurve A)) ≫ π A := by
    apply (cancel_epi e.hom).mp
    change e.hom ≫ (e.inv ≫ a ≫ ξ B) ≫ π B = _
    rw [← Category.assoc,e.hom_inv_id_assoc,Category.assoc,hπ,coordinateGenericIso_eq]
    exact (Category.assoc _ _ _).symm
  let : IsProper (π B) := compactStructureMap_isProper B
  obtain ⟨g,hg,hgen⟩ := CurveGlobalMonomial.exists_extension (π A) (π B)
    (compactCurve_stalkDVR A) η hη
  refine ⟨g,hg,?_⟩
  rw [coordinateGenericIso_eq A, Category.assoc]
  change e.hom ≫ ((compactCurve A).fromSpecStalk (genericPoint (compactCurve A)) ≫ g) = _
  rw [hgen]
  exact e.hom_inv_id_assoc (a ≫ ξ B)

/-- An isomorphism of the indicated function fields gives an
isomorphism of the original smooth compact auxiliary curves. -/
theorem exists_compactAuxiliary_iso_of_fieldEquiv (A B : AuxiliaryCurve)
    (e : CurveField B ≃ₐ[ℂ] CurveField A) :
    ∃ g : compactCurve A ≅ compactCurve B,
      g.hom ≫ π B = π A ∧
      ξ A ≫ g.hom = Spec.map (CommRingCat.ofHom e.toRingHom) ≫ ξ B := by
  let a := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
  obtain ⟨g,hg,hm⟩ := exists_compactAuxiliary_map_of_fieldHom A B e.toAlgHom
  obtain ⟨f,hf,hn⟩ := exists_compactAuxiliary_map_of_fieldHom B A e.symm.toAlgHom
  let : IsProper (π A) := compactStructureMap_isProper A
  let : IsProper (π B) := compactStructureMap_isProper B
  have hgf : g ≫ f = 𝟙 (compactCurve A) := by
    apply ext_of_isDominant_of_isSeparated (π A) _ (ξ A)
    · rw [← Category.assoc,hm,Category.assoc,hn]
      exact (a.hom_inv_id_assoc (ξ A)).trans (Category.comp_id _).symm
    · simp only [Category.assoc,hf,hg,Category.id_comp]
  have hfg : f ≫ g = 𝟙 (compactCurve B) := by
    apply ext_of_isDominant_of_isSeparated (π B) _ (ξ B)
    · rw [← Category.assoc,hn,Category.assoc,hm]
      exact (a.inv_hom_id_assoc (ξ B)).trans (Category.comp_id _).symm
    · simp only [Category.assoc,hg,hf,Category.id_comp]
  exact ⟨⟨g,f,hgf,hfg⟩,hg,hm⟩

/-- The two named auxiliary compact models are isomorphic over
`Spec ℂ` by the original quartic and Weierstrass coordinates. -/
theorem exists_compactAuxiliaryEllipticIso :
    ∃ g : compactCurve .E_g ≅ compactCurve .E₀,
      g.hom ≫ π .E₀ = π .E_g ∧
      ξ .E_g ≫ g.hom =
        Spec.map (CommRingCat.ofHom gaussianAuxiliaryEllipticFieldEquiv.toRingHom) ≫ ξ .E₀ :=
  exists_compactAuxiliary_iso_of_fieldEquiv .E_g .E₀ gaussianAuxiliaryEllipticFieldEquiv

/-- The original quartic rotation and the inverse Weierstrass rotation
commute with the actual isomorphism of the compact auxiliary curves. -/
theorem exists_compactAuxiliaryEllipticIso_with_rotations :
    ∃ (g : compactCurve .E_g ≅ compactCurve .E₀)
      (s : compactCurve .E_g ≅ compactCurve .E_g)
      (t : compactCurve .E₀ ≅ compactCurve .E₀),
      g.hom ≫ π .E₀ = π .E_g ∧ s.hom ≫ π .E_g = π .E_g ∧ t.hom ≫ π .E₀ = π .E₀ ∧
      ξ .E_g ≫ g.hom =
        Spec.map (CommRingCat.ofHom gaussianAuxiliaryEllipticFieldEquiv.toRingHom) ≫ ξ .E₀ ∧
      ξ .E_g ≫ s.hom =
        Spec.map (CommRingCat.ofHom gaussianAuxiliaryQuarticDeck.toRingHom) ≫ ξ .E_g ∧
      ξ .E₀ ≫ t.hom =
        Spec.map (CommRingCat.ofHom gaussianAuxiliaryWeierstrassDeck.toRingHom) ≫ ξ .E₀ ∧
      s.hom ≫ g.hom = g.hom ≫ t.hom := by
  let e := gaussianAuxiliaryEllipticFieldEquiv
  let u := gaussianAuxiliaryQuarticDeck
  let v := gaussianAuxiliaryWeierstrassDeck
  obtain ⟨g,hg,hgη⟩ := exists_compactAuxiliaryEllipticIso
  obtain ⟨s,hs,hsη⟩ := exists_compactAuxiliary_iso_of_fieldEquiv .E_g .E_g u
  obtain ⟨t,ht,htη⟩ := exists_compactAuxiliary_iso_of_fieldEquiv .E₀ .E₀ v
  let : IsProper (π .E₀) := compactStructureMap_isProper .E₀
  let uR := CommRingCat.ofHom u.toRingHom
  let vR := CommRingCat.ofHom v.toRingHom
  let eR := CommRingCat.ofHom e.toRingHom
  have hRing : eR ≫ uR = vR ≫ eR := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change u (e x) = e (e.symm (u (e x)))
    exact (e.apply_symm_apply _).symm
  have hSpec : Spec.map uR ≫ Spec.map eR = Spec.map eR ≫ Spec.map vR := by
    calc
      Spec.map uR ≫ Spec.map eR = Spec.map (eR ≫ uR) := (Spec.map_comp _ _).symm
      _ = Spec.map (vR ≫ eR) := congrArg Spec.map hRing
      _ = Spec.map eR ≫ Spec.map vR := Spec.map_comp _ _
  refine ⟨g,s,t,hg,hs,ht,hgη,hsη,htη,?_⟩
  apply ext_of_isDominant_of_isSeparated (π .E₀) _ (ξ .E_g)
  · calc
      ξ .E_g ≫ (s.hom ≫ g.hom) = (ξ .E_g ≫ s.hom) ≫ g.hom :=
        (Category.assoc _ _ _).symm
      _ = (Spec.map uR ≫ ξ .E_g) ≫ g.hom :=
        congrArg (fun f => f ≫ g.hom) hsη
      _ = Spec.map uR ≫ (ξ .E_g ≫ g.hom) := Category.assoc _ _ _
      _ = Spec.map uR ≫ (Spec.map eR ≫ ξ .E₀) :=
        congrArg (fun f => Spec.map uR ≫ f) hgη
      _ = (Spec.map uR ≫ Spec.map eR) ≫ ξ .E₀ := (Category.assoc _ _ _).symm
      _ = (Spec.map eR ≫ Spec.map vR) ≫ ξ .E₀ := congrArg (fun f => f ≫ ξ .E₀) hSpec
      _ = Spec.map eR ≫ (Spec.map vR ≫ ξ .E₀) := Category.assoc _ _ _
      _ = Spec.map eR ≫ (ξ .E₀ ≫ t.hom) := congrArg (fun f => Spec.map eR ≫ f) htη.symm
      _ = (Spec.map eR ≫ ξ .E₀) ≫ t.hom := (Category.assoc _ _ _).symm
      _ = (ξ .E_g ≫ g.hom) ≫ t.hom := congrArg (fun f => f ≫ t.hom) hgη.symm
      _ = ξ .E_g ≫ (g.hom ≫ t.hom) := Category.assoc _ _ _
  · simp only [Category.assoc,hg,hs,ht]

#print axioms exists_compactAuxiliary_map_of_fieldHom
#print axioms exists_compactAuxiliaryEllipticIso
#print axioms exists_compactAuxiliaryEllipticIso_with_rotations

end

end MumfordUpstream.GaussianAuxiliaryCurves
