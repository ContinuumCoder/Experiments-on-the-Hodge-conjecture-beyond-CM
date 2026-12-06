import MumfordUpstream.AffineRegularPrincipalDescent
import MumfordUpstream.AffineEtaleOverlap

/-! Regular principal equations on an affine étale neighbourhood descend
to an affine Zariski neighbourhood of the same point. -/

namespace MumfordUpstream

open AlgebraicGeometry CategoryTheory
open OAI.AlgebraicGeometry.Resolution.Blowups

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem regularPrincipalIdeal_of_affineEtale
    {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X] {S : CommRingCat.{0}}
    (I : X.IdealSheafData) (p : Spec S ⟶ X) [Etale p] (z : Spec S)
    (t : S) (ht : IsRegular t)
    (hI : I.comap p = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t})))).ker) :
    ∃ U : X.affineOpens, p z ∈ U.1 ∧ ∃ a : Γ(X, U.1), IsRegular a ∧ I.ideal U = Ideal.span {a} := by
  let C := X.affineCover
  let l := C.idx (p z)
  let R := Γ(C.X l, ⊤)
  let j : Spec R ⟶ X := (C.X l).isoSpec.inv ≫ C.f l
  let : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion ((C.X l).isoSpec.inv ≫ C.f l))
  obtain ⟨x,hx⟩ := C.covers (p z)
  have hp : p z ∈ Set.range j := by
    refine ⟨(C.X l).isoSpec.hom x, ?_⟩
    change (((C.X l).isoSpec.hom ≫ (C.X l).isoSpec.inv) ≫ C.f l) x = _
    rw [Iso.hom_inv_id, Category.id_comp]
    exact hx
  obtain ⟨T,e,u,v,_,hz,hu,hv,he,he'⟩ := exists_affine_etale_overlap
    p (𝟙 (Spec S)) j (𝟙 (Spec S)) hp (Set.mem_range_self z)
  obtain ⟨w,hw⟩ := hz
  have heS : e = Spec.map v := by simpa only [Category.comp_id] using he'
  let : Etale (Spec.map u) := hu
  let : Etale (Spec.map v) := hv
  let : Nonempty (Spec R) := ⟨Spec.map u w⟩
  let : IsIntegral (Spec R) := isIntegral_of_isOpenImmersion j
  let : IsDomain R := Function.Injective.isDomain (Scheme.ΓSpecIso R).inv.hom
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).injective
  let : IsLocallyNoetherian (Spec R) := isLocallyNoetherian_of_isOpenImmersion j
  let : IsNoetherianRing Γ(Spec R, ⊤) := IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  let : IsNoetherianRing R := isNoetherianRing_of_surjective _ _ _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).hom).surjective
  let : Algebra S T := v.hom.toAlgebra
  let : Module.Flat S T := RingHom.flat_algebraMap_iff.mp
    ((HasRingHomProperty.Spec_iff (P := @Flat) (φ := v)).mp inferInstance)
  have hEq : (I.comap j).comap (Spec.map u) =
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {v.hom t})))).ker := by
    rw [← Scheme.IdealSheafData.comap_comp, ← he, Scheme.IdealSheafData.comap_comp, hI, heS]
    change ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t})))).ker.comap
      (Spec.map (CommRingCat.ofHom (algebraMap S T)))) = _
    rw [Affine.QuotientBaseChange.Construction.affineQuotient_kernel_comap, Ideal.map_span, Set.image_singleton]
    rfl
  have hT : IsRegular (v.hom t) := Mumford.isRegular_algebraMap_of_flat ht
  obtain ⟨U,hU,a,ha,hA⟩ := affineIdeal_regularPrincipal_from_flatChart (I.comap j) u w (v.hom t) hT hEq
  obtain ⟨V,hV,b,hb,hB⟩ := regularPrincipalIdeal_transport_openImmersion I j U hU a ha hA
  have hPoint : j (Spec.map u w) = p z := by
    change (Spec.map u ≫ j) w = _
    rw [← he, Scheme.Hom.comp_apply, hw]
  exact ⟨V, hPoint ▸ hV, b, hb, hB⟩

private theorem regularPrincipalIdeal_restrict
    {X : Scheme.{0}} (I : X.IdealSheafData) {U V : X.affineOpens} (hVU : V.1 ≤ U.1)
    (t : Γ(X, U.1)) (ht : IsRegular t) (hI : I.ideal U = Ideal.span {t}) :
    let a := X.presheaf.map (homOfLE hVU).op t
    IsRegular a ∧ I.ideal V = Ideal.span {a} := by
  let ρ := X.presheaf.map (homOfLE hVU).op
  have hρ : ρ.hom.Flat := by
    have hmap := HasRingHomProperty.appLE (P := @Flat) (f := 𝟙 X) (by infer_instance) U V
      (show V.1 ≤ (𝟙 X) ⁻¹ᵁ U.1 by simpa only [Scheme.Hom.id_preimage] using hVU)
    convert hmap using 1
    simp [Scheme.Hom.appLE, ρ]
  let : Algebra Γ(X, U.1) Γ(X, V.1) := ρ.hom.toAlgebra
  let : Module.Flat Γ(X, U.1) Γ(X, V.1) := RingHom.flat_algebraMap_iff.mp hρ
  refine ⟨Mumford.isRegular_algebraMap_of_flat ht,?_⟩
  rw [← I.map_ideal hVU, hI, Ideal.map_span, Set.image_singleton]
  rfl

/-- Restricting a locally regular principal ideal to an open immersion
preserves its local equations. -/
theorem regularPrincipalIdeal_comap_openImmersion
    {X Y : Scheme.{0}} (I : X.IdealSheafData) (f : Y ⟶ X) [IsOpenImmersion f]
    (y : Y) {U : X.affineOpens} (hy : f y ∈ U.1) (t : Γ(X, U.1))
    (ht : IsRegular t) (hI : I.ideal U = Ideal.span {t}) :
    ∃ V : Y.affineOpens, y ∈ V.1 ∧ ∃ a : Γ(Y, V.1), IsRegular a ∧ (I.comap f).ideal V = Ideal.span {a} := by
  obtain ⟨V, hV, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset (U := f ⁻¹ᵁ U.1) hy
  let Vₐ : Y.affineOpens := ⟨V,hV⟩
  let W : X.affineOpens := ⟨f ''ᵁ V, hV.image_of_isOpenImmersion f⟩
  have hWU : W.1 ≤ U.1 := by
    rintro _ ⟨v, hv, rfl⟩
    exact hVU hv
  let ρ := X.presheaf.map (homOfLE hWU).op
  obtain ⟨hs,hW⟩ := regularPrincipalIdeal_restrict I hWU t ht hI
  let e := (f.appIso V).commRingCatIsoToRingEquiv
  have hZ : (I.comap f).ideal Vₐ = (I.ideal W).comap e.symm := I.ideal_comap_of_isOpenImmersion f Vₐ
  have ha : IsRegular (e (ρ t)) :=
    OAI.AlgebraicGeometry.Divisors.LineBundles.RegularRingEquiv.BundleCycles.regular_ringEquiv e _
      hs
  refine ⟨Vₐ,hyV,e (ρ t),ha,?_⟩
  rw [hZ,hW, ← Ideal.map_symm, Ideal.map_span, Set.image_singleton]
  rfl

/-- Two regular principal equations can be placed on the same affine
neighbourhood, where their product cuts out the sum of the divisors. -/
theorem regularPrincipalIdeal_mul {X : Scheme.{0}} (I J : X.IdealSheafData) (x : X)
    {U V : X.affineOpens} (hxU : x ∈ U.1) (hxV : x ∈ V.1)
    (s : Γ(X, U.1)) (t : Γ(X, V.1)) (hs : IsRegular s) (ht : IsRegular t)
    (hI : I.ideal U = Ideal.span {s}) (hJ : J.ideal V = Ideal.span {t}) :
    ∃ W : X.affineOpens, x ∈ W.1 ∧
      ∃ a b : Γ(X, W.1), IsRegular a ∧ IsRegular b ∧
        I.ideal W = Ideal.span {a} ∧ J.ideal W = Ideal.span {b} ∧ (I * J).ideal W = Ideal.span {a * b} := by
  obtain ⟨W,hW,hxW,hWUV⟩ := exists_isAffineOpen_mem_and_subset (U := U.1 ⊓ V.1) (show x ∈ U.1 ⊓ V.1 from ⟨hxU,hxV⟩)
  let Wₐ : X.affineOpens := ⟨W,hW⟩
  have hWU : Wₐ.1 ≤ U.1 := le_trans hWUV inf_le_left
  have hWV : Wₐ.1 ≤ V.1 := le_trans hWUV inf_le_right
  obtain ⟨ha,hA⟩ := regularPrincipalIdeal_restrict I hWU s hs hI
  obtain ⟨hb,hB⟩ := regularPrincipalIdeal_restrict J hWV t ht hJ
  refine ⟨Wₐ,hxW,_,_,ha,hb,hA,hB,?_⟩
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, hA, hB, Ideal.span_singleton_mul_span_singleton]

#print axioms regularPrincipalIdeal_of_affineEtale
#print axioms regularPrincipalIdeal_comap_openImmersion
#print axioms regularPrincipalIdeal_mul

end
end MumfordUpstream
