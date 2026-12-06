import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import OAI.AlgebraicTopology.Cohomology.Singular.SheafGluing

/-! Maps between derived sheaf complexes concentrated in the same
cohomological degree are determined by their maps on all stalks in
that degree. -/

namespace MumfordUpstream

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

theorem derivedHom_ext_of_singleCohomology {C : Type*}
    [Category C] [Abelian C] [HasDerivedCategory C]
    {K L : DerivedCategory C} (n : ℤ)
    [K.IsGE n] [K.IsLE n] [L.IsGE n] [L.IsLE n] {f g : K ⟶ L}
    (h : (DerivedCategory.homologyFunctor C n).map f =
      (DerivedCategory.homologyFunctor C n).map g) : f = g := by
  obtain ⟨A,⟨eK⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE K n
  obtain ⟨B,⟨eL⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE L n
  let H := DerivedCategory.homologyFunctor C n
  let S := DerivedCategory.singleFunctor C n
  obtain ⟨u,hu⟩ := S.map_surjective (eK.inv ≫ f ≫ eL.hom)
  obtain ⟨v,hv⟩ := S.map_surjective (eK.inv ≫ g ≫ eL.hom)
  have hH : H.map (S.map u) = H.map (S.map v) := by
    rw [hu,hv,Functor.map_comp,Functor.map_comp,Functor.map_comp,Functor.map_comp,h]
  let η := (DerivedCategory.singleFunctorCompHomologyFunctorIso C n).hom
  have hηu : H.map (S.map u) ≫ η.app B = η.app A ≫ u := η.naturality u
  have hηv : H.map (S.map v) ≫ η.app B = η.app A ≫ v := η.naturality v
  have huv : u = v := by
    apply (cancel_epi (η.app A)).mp
    rw [← hηu,← hηv,hH]
  have hfg : eK.inv ≫ f ≫ eL.hom = eK.inv ≫ g ≫ eL.hom :=
    hu.symm.trans (huv ▸ hv)
  exact (cancel_mono eL.hom).mp ((cancel_epi eK.inv).mp hfg)

theorem boundedBelowDerivedHom_ext_of_singleCohomology {C : Type*}
    [Category C] [Abelian C] [HasDerivedCategory C]
    {K L : DerivedCategory.Plus C} (n : ℤ)
    [K.IsGE n] [K.IsLE n] [L.IsGE n] [L.IsLE n] {f g : K ⟶ L}
    (h : (DerivedCategory.Plus.homologyFunctor C n).map f =
      (DerivedCategory.Plus.homologyFunctor C n).map g) : f = g := by
  let F := DerivedCategory.Plus.ι (C := C)
  let : (F.obj K).IsGE n := (K.isGE_ι_obj_iff n).2 inferInstance
  let : (F.obj K).IsLE n := (K.isLE_ι_obj_iff n).2 inferInstance
  let : (F.obj L).IsGE n := (L.isGE_ι_obj_iff n).2 inferInstance
  let : (F.obj L).IsLE n := (L.isLE_ι_obj_iff n).2 inferInstance
  exact F.map_injective (derivedHom_ext_of_singleCohomology n h)

/-- Stalks jointly detect equality of morphisms of module sheaves. -/
theorem moduleSheafHom_ext_of_stalk {X : TopCat.{0}} {R : Type} [Ring R]
    {F G : X.Sheaf (ModuleCat.{0} R)} {f g : F ⟶ G}
    (h : ∀ x : X, (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x).map f.hom =
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x).map g.hom) : f = g := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  apply TopCat.Presheaf.section_ext G U.unop
  intro x hx
  rw [← TopCat.Presheaf.stalkFunctor_map_germ_apply U.unop x hx f.hom s,
    ← TopCat.Presheaf.stalkFunctor_map_germ_apply U.unop x hx g.hom s,h x]

/-- For a pure supported comparison complex, the meridian determines
the global derived morphism once it determines the induced stalk maps. -/
theorem boundedBelowDerivedSheafHom_ext_of_singleStalk {X : TopCat.{0}} {R : Type} [Ring R]
    [HasDerivedCategory (X.Sheaf (ModuleCat.{0} R))]
    {K L : DerivedCategory.Plus (X.Sheaf (ModuleCat.{0} R))} (n : ℤ)
    [K.IsGE n] [K.IsLE n] [L.IsGE n] [L.IsLE n] {f g : K ⟶ L}
    (h : ∀ x : X, (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x).map
        ((DerivedCategory.Plus.homologyFunctor _ n).map f).hom =
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} R) x).map
        ((DerivedCategory.Plus.homologyFunctor _ n).map g).hom) : f = g :=
  boundedBelowDerivedHom_ext_of_singleCohomology n (moduleSheafHom_ext_of_stalk h)

#print axioms boundedBelowDerivedSheafHom_ext_of_singleStalk

end
end MumfordUpstream
