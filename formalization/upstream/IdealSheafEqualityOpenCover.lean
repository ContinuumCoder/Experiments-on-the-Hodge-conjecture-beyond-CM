import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! Scheme ideal sheaves are equal when they agree near every point. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private theorem idealSheaf_le_of_pointed_open_checks {X : Scheme.{0}} (I J : X.IdealSheafData)
    (H : ∀ x : X, ∃ (Y : Scheme.{0}) (e : Y ⟶ X), IsOpenImmersion e ∧
      x ∈ Set.range e ∧ I.comap e = J.comap e) : I ≤ J := by
  intro V z hz
  let i := J.subschemeι
  suffices h : i.app V.1 z = 0 by
    change z ∈ J.ideal V
    rwa [← Scheme.IdealSheafData.ker_subschemeι J,Scheme.Hom.ker_apply,RingHom.mem_ker]
  apply TopCat.Presheaf.IsSheaf.section_ext J.subscheme.sheaf.property
  intro x hx
  obtain ⟨Y,e,hOpen,⟨y,hy⟩,hEq⟩ := H (i x)
  let : IsOpenImmersion e := hOpen
  have hyV : y ∈ e ⁻¹ᵁ V.1 := by
    change e y ∈ V.1
    rwa [hy]
  obtain ⟨U,hU,hyU,hUV⟩ := exists_isAffineOpen_mem_and_subset hyV
  let U₀ : Y.affineOpens := ⟨U,hU⟩
  let W : X.affineOpens := ⟨e ''ᵁ U,hU.image_of_isOpenImmersion e⟩
  have hWV : W.1 ≤ V.1 := by rintro _ ⟨b,hb,rfl⟩; exact hUV hb
  have hxW : x ∈ i ⁻¹ᵁ W.1 := ⟨y,hyU,hy⟩
  refine ⟨i ⁻¹ᵁ W.1,(Opens.map i.base).monotone hWV,hxW,?_⟩
  let a := (e.appIso U).inv.hom
  have he : (I.ideal W).comap a = (J.ideal W).comap a := by
    rw [← I.ideal_comap_of_isOpenImmersion e U₀, ← J.ideal_comap_of_isOpenImmersion e U₀, hEq]
  have hIJ : I.ideal W = J.ideal W := by
    have hE := congrArg (Ideal.map a) he
    have hA := (ConcreteCategory.bijective_of_isIso (e.appIso U).inv).surjective
    rwa [Ideal.map_comap_of_surjective _ hA,Ideal.map_comap_of_surjective _ hA] at hE
  let r := X.presheaf.map (homOfLE hWV).op
  have hzW : r z ∈ I.ideal W := by
    rw [← I.map_ideal hWV]
    exact Ideal.mem_map_of_mem _ hz
  rw [hIJ] at hzW
  have hz0 : i.app W.1 (r z) = 0 := by
    change r z ∈ RingHom.ker (i.app W.1).hom
    rw [← Scheme.Hom.ker_apply i W, Scheme.IdealSheafData.ker_subschemeι]
    exact hzW
  rw [map_zero]
  exact (ConcreteCategory.congr_hom (i.naturality (homOfLE hWV).op) z).symm.trans hz0

theorem idealSheaf_eq_of_pointed_open_checks {X : Scheme.{0}} (I J : X.IdealSheafData)
    (H : ∀ x : X, ∃ (Y : Scheme.{0}) (e : Y ⟶ X), IsOpenImmersion e ∧
      x ∈ Set.range e ∧ I.comap e = J.comap e) : I = J := by
  apply (idealSheaf_le_of_pointed_open_checks I J H).antisymm
  apply idealSheaf_le_of_pointed_open_checks J I
  intro x
  obtain ⟨Y,e,he,hx,h⟩ := H x
  exact ⟨Y,e,he,hx,h.symm⟩

#print axioms idealSheaf_eq_of_pointed_open_checks

end MumfordUpstream
