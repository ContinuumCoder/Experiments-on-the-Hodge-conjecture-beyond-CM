import MumfordUpstream.SmoothAffineCrossingDescent
import OAI.AlgebraicGeometry.Resolution.Blowups.GlobalBlowup.OpenMap

/-! In the actual affine section ring, a Zariski residue chart keeps
its two global ideal sheaves as principal crossing equations. -/

namespace MumfordUpstream.AlgebraicExteriorModuleSheaf

open AlgebraicGeometry CategoryTheory
open Mumford.Cubic
open OAI.AlgebraicGeometry.Comparison.Betti.Algebraic.Sheaves
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace
open OAI.AlgebraicGeometry.Resolution.Blowups
open GlobalBlowup.OpenMap.Construction GlobalBlowup.MapGluing.Construction

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

attribute [local instance] sectionAlgebra

private abbrev quotientIdeal {A : CommRingCat.{0}} (g : A) : (Spec A).IdealSheafData :=
  (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {g})))).ker

theorem zariskiCrossing_in_sectionCoordinates_with_unit
    (Y : Over complexBase) (I E : Y.left.IdealSheafData)
    {A : CommRingCat.{0}} [Algebra ℂ A] {ι : Type} [Fintype ι] [LinearOrder ι]
    (c : AffineCrossingData A ι) (j : Spec A ⟶ Y.left) [IsOpenImmersion j]
    (hjℂ : j ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (hg : I.comap j = quotientIdeal c.g) (ht : E.comap j = quotientIdeal c.t) :
    ∃ U : Y.left.affineOpens, (U.1 : Set Y.left) = Set.range j ∧
      ∃ d : AffineCrossingData Γ(Y.left,U.1) ι,
        I.ideal U = Ideal.span {d.g} ∧ E.ideal U = Ideal.span {d.t} ∧ (c.t = 1 → d.t = 1) ∧
        ∀ n, (d.logResidueShortComplex n).ShortExact := by
  let V : (Spec A).affineOpens := ⟨⊤,isAffineOpen_top _⟩
  let U := openImageAffine j V
  let R := Γ(Y.left,U.1)
  let e : R ≃+* A := (openImageSectionEquiv j V).trans (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv
  have he : Spec.map (CommRingCat.ofHom e.toRingHom) ≫ U.2.fromSpec = j := by
    have hV : Spec.map (Scheme.ΓSpecIso A).hom ≫ V.2.fromSpec = 𝟙 _ := by
      change Spec.map (Scheme.ΓSpecIso A).hom ≫ (isAffineOpen_top _).fromSpec = _
      rw [IsAffineOpen.fromSpec_top, ← Scheme.isoSpec_Spec_hom, Iso.hom_inv_id]
    have he' : e.toRingHom = (Scheme.ΓSpecIso A).hom.hom.comp (openImageSectionEquiv j V).toRingHom := rfl
    rw [he', CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
      openImageSectionEquiv_over j V, ← Category.assoc]
    change (Spec.map (Scheme.ΓSpecIso A).hom ≫ V.2.fromSpec) ≫ j = _
    rw [hV, Category.id_comp]
  have hℂ : ∀ x : ℂ, e (algebraMap ℂ R x) = algebraMap ℂ A x := by
    have h := congrArg (· ≫ Y.hom) he
    rw [Category.assoc,affineFromSpec_complexStructure Y U.2,hjℂ,← Spec.map_comp] at h
    have h' := Spec.map_injective h
    intro x
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h') x
  let : Algebra A R := e.symm.toRingHom.toAlgebra
  let : IsScalarTower ℂ A R := IsScalarTower.of_algebraMap_eq (fun x => e.injective (by
    change e (algebraMap ℂ R x) = e (e.symm (algebraMap ℂ A x))
    rw [hℂ,e.apply_symm_apply]))
  let : Algebra.Etale A R := (RingHom.Etale.of_bijective (f := e.symm.toRingHom) e.symm.bijective).toAlgebra
  let d := c.etaleBaseChange (B := R)
  have hMap (L : Y.left.IdealSheafData) (a : A) (hL : L.comap j = quotientIdeal a) :
      L.ideal U = Ideal.span {algebraMap A R a} := by
    have h : (L.ideal U).map e.toRingHom = Ideal.span {a} := by
      change (L.ideal U).map ((Scheme.ΓSpecIso A).hom.hom.comp (openImageSectionEquiv j V).toRingHom) = _
      rw [← Ideal.map_map, openImageSectionEquiv_ideal j L V,hL,Scheme.Hom.ker_apply]
      change (RingHom.ker (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {a})))).appTop.hom).map
        (Scheme.ΓSpecIso A).hom.hom = _
      rw [specMapKerTop,Ideal.mk_ker]
      exact Ideal.map_comap_of_surjective _ (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv.surjective _
    have h' := congrArg (Ideal.map e.symm.toRingHom) h
    have hi : e.symm.toRingHom.comp e.toRingHom = RingHom.id R := RingHom.ext e.symm_apply_apply
    rw [Ideal.map_map,hi,Ideal.map_id,Ideal.map_span,Set.image_singleton] at h'
    exact h'
  have hU : (U.1 : Set Y.left) = Set.range j := by
    change (j ''ᵁ (⊤ : (Spec A).Opens) : Set Y.left) = _
    rw [Scheme.Hom.image_top_eq_opensRange]
    rfl
  have ht' (ht₁ : c.t = 1) : d.t = 1 := by
    change algebraMap A R c.t = 1
    rw [ht₁,map_one]
  exact ⟨U,hU,d,hMap I c.g hg,hMap E c.t ht,ht',d.logResidueShortComplex_shortExact⟩

theorem zariskiCrossing_in_sectionCoordinates
    (Y : Over complexBase) (I E : Y.left.IdealSheafData)
    {A : CommRingCat.{0}} [Algebra ℂ A] {ι : Type} [Fintype ι] [LinearOrder ι]
    (c : AffineCrossingData A ι) (j : Spec A ⟶ Y.left) [IsOpenImmersion j]
    (hjℂ : j ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (hg : I.comap j = quotientIdeal c.g) (ht : E.comap j = quotientIdeal c.t) :
    ∃ U : Y.left.affineOpens, (U.1 : Set Y.left) = Set.range j ∧
      ∃ d : AffineCrossingData Γ(Y.left,U.1) ι,
        I.ideal U = Ideal.span {d.g} ∧ E.ideal U = Ideal.span {d.t} ∧
        ∀ n, (d.logResidueShortComplex n).ShortExact := by
  obtain ⟨U,hU,d,hg',ht',_,h⟩ := zariskiCrossing_in_sectionCoordinates_with_unit Y I E c j hjℂ hg ht
  exact ⟨U,hU,d,hg',ht',h⟩

#print axioms zariskiCrossing_in_sectionCoordinates_with_unit
#print axioms zariskiCrossing_in_sectionCoordinates

end
end MumfordUpstream.AlgebraicExteriorModuleSheaf
