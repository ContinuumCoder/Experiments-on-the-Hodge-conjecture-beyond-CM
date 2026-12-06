import MumfordUpstream.AdditiveDerivedSectionsConnectingReadout

/-! Naturality of the additive integer-cochain comparison with derived sections. -/

namespace MumfordUpstream.RelativeOpenDeRhamCone

open CategoryTheory HomologicalComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev B := AddCommGrpCat.{0}
local instance additiveCochainReadoutGroupDerived : HasDerivedCategory B := HasDerivedCategory.standard _
private abbrev I := DerivedCategory.Plus.ι (C := B)
private abbrev Q (A : Type*) [Category A] [Abelian A] [HasDerivedCategory A] := DerivedCategory.Plus.Q (C := A)
private abbrev H := DerivedCategory.Plus.homologyFunctor B
private abbrev H₀ := DerivedCategory.homologyFunctor B

/-- This readout uses the original homology factorization of the
unbounded localization, restricted to the bounded-below source. -/
theorem additivePlusCochainReadout_hom (K : CochainComplex.Plus B) (n : ℤ) :
    (additivePlusCochainReadout K n).hom = (DerivedCategory.homologyFunctorFactors B n).hom.app K.obj := by
  change (H₀ n).map ((DerivedCategory.Plus.QCompιIso B).hom.app K) ≫ _ = _
  have h : (DerivedCategory.Plus.QCompιIso B).hom.app K = 𝟙 _ := rfl
  erw [h, (H₀ n).map_id, Category.id_comp]
  rfl

theorem additivePlusCochainReadout_naturality {K L : CochainComplex.Plus B} (f : K ⟶ L) (n : ℤ) :
    (H n).map ((Q B).map f) ≫ (additivePlusCochainReadout L n).hom =
      (additivePlusCochainReadout K n).hom ≫ homologyMap f.hom n := by
  let e := (DerivedCategory.Plus.QCompιIso B).hom
  let h := (DerivedCategory.homologyFunctorFactors B n).hom
  have he := congrArg (H₀ n).map (e.naturality f)
  have hh := h.naturality f.hom
  change (H₀ n).map (I.map ((Q B).map f)) ≫ (H₀ n).map (e.app L) ≫ h.app L.obj =
    ((H₀ n).map (e.app K) ≫ h.app K.obj) ≫ homologyMap f.hom n
  simp only [Functor.map_comp,Functor.comp_map] at he
  simp only [Category.assoc]
  erw [reassoc_of% he,hh]
  rfl

variable {A : Type*} [Category A] [Abelian A] [HasDerivedCategory A] [EnoughInjectives A]
  (F : A ⥤ B) [F.Additive]

private abbrev M := F.mapCochainComplexPlus
private abbrev R := F.rightDerivedFunctorPlus
private abbrev u := F.rightDerivedFunctorPlusUnit

/-- If the sections units are invertible, comparison with ordinary
cochain sections uses the actual induced map before deriving sections. -/
theorem additiveDerivedSectionsCochainReadout_naturality {K L : CochainComplex.Plus A}
    (f : K ⟶ L) (hK : IsIso ((u F).app K)) (hL : IsIso ((u F).app L)) (n : ℤ) :
    ((R F) ⋙ H n).map ((Q A).map f) ≫ (additiveDerivedSectionsCochainReadout F L hL n).hom =
      (additiveDerivedSectionsCochainReadout F K hK n).hom ≫ (homologyMap ((M F).map f).hom n) := by
  let a := @asIso _ _ _ _ ((u F).app K) hK
  let b := @asIso _ _ _ _ ((u F).app L) hL
  let f₀ := (Q B).map ((M F).map f)
  let f₁ := (R F).map ((Q A).map f)
  have he : f₀ ≫ b.hom = a.hom ≫ f₁ := (u F).naturality f
  have hh : f₁ ≫ b.inv = a.inv ≫ f₀ := by
    apply (cancel_mono b.hom).mp
    erw [Category.assoc,b.inv_hom_id,Category.assoc,he,a.inv_hom_id_assoc]
    exact Category.comp_id f₁
  have hc := congrArg (H n).map hh
  simp only [Functor.map_comp] at hc
  let s := (additivePlusCochainReadout ((M F).obj K) n).hom
  let t := (additivePlusCochainReadout ((M F).obj L) n).hom
  have hd : (H n).map f₀ ≫ t = s ≫ homologyMap ((M F).map f).hom n :=
    additivePlusCochainReadout_naturality ((M F).map f) n
  change (H n).map f₁ ≫ ((H n).map b.inv ≫ t) =
    ((H n).map a.inv ≫ s) ≫ homologyMap ((M F).map f).hom n
  erw [← Category.assoc, hc, Category.assoc, hd, Category.assoc]
  exact (Category.assoc _ _ _).symm

#print axioms additiveDerivedSectionsCochainReadout_naturality

end
end MumfordUpstream.RelativeOpenDeRhamCone
