import Mumford.DeligneIntersectionNaturality
import MumfordUpstream.DerivedShiftDescent

/-! # A normalized derived comparison of a composite commutes with shifts -/

namespace MumfordUpstream.DerivedCompositeShift

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Mumford.DeligneIntersectionComplex MumfordUpstream.DerivedShiftDescent

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 840000

variable {C D V : Type*} [Category C] [Category D] [Category V]
  [Abelian C] [Abelian D] [Abelian V]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory V]
  [EnoughInjectives C] [EnoughInjectives D]
  (F : C ⥤ D) (G : D ⥤ V) (H : C ⥤ V)
  [F.Additive] [G.Additive] [H.Additive]

/-- The mathlib shift structure, specified explicitly to avoid an ambiguity
with imported alternative injective-model instances. -/
abbrev standardRightDerivedCommShift (F : C ⥤ D) [F.Additive] : F.rightDerivedFunctorPlus.CommShift ℤ :=
  inferInstance

private theorem cochainCompositeComparison_commShift (η : F ⋙ G ≅ H) :
    NatTrans.CommShift (mapCochainComplexPlusCompNatIso F G η).hom ℤ := by
  let i := CochainComplex.Plus.ι C
  let j := CochainComplex.Plus.ι D
  let k := CochainComplex.Plus.ι V
  let c := ComplexShape.up ℤ
  let A := F.mapHomologicalComplex c
  let B := G.mapHomologicalComplex c
  let FC := F.mapCochainComplexPlus
  let GC := G.mapCochainComplexPlus
  let e := (mapCochainComplexPlusCompNatIso F G η).hom
  let s : (FC ⋙ GC) ⋙ k ≅ i ⋙ A ⋙ B :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ G.mapCochainComplexPlusCompι ≪≫
      (Functor.associator FC j B).symm ≪≫ Functor.isoWhiskerRight F.mapCochainComplexPlusCompι B ≪≫
      Functor.associator i A B
  let t := Functor.isoWhiskerLeft i (Functor.mapHomologicalComplexCompIso η c)
  let p := H.mapCochainComplexPlusCompι.symm
  have ht : Functor.whiskerRight e k = s.hom ≫ t.hom ≫ p.hom := by
    apply NatTrans.ext
    funext K
    apply HomologicalComplex.Hom.ext
    funext n
    change (e.app K).hom.f n = ((s.hom.app K ≫ t.hom.app K ≫ p.hom.app K).f n)
    rw [mapCochainComplexPlusCompNatIso_hom_f]
    simp only [s, p, Functor.mapCochainComplexPlusCompι, Iso.trans_hom, NatTrans.comp_app,
      Iso.symm_hom, Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, B.map_id, Category.id_comp, Category.comp_id]
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, Category.id_comp, Category.comp_id]
    let M := G.obj (F.obj (K.obj.X n))
    let N := H.obj (K.obj.X n)
    let t₀ : M ⟶ N := (t.hom.app K).f n
    change η.hom.app (K.obj.X n) = (𝟙 M ≫ 𝟙 M ≫ 𝟙 M ≫ 𝟙 M) ≫ t₀ ≫ 𝟙 N
    simp only [Category.id_comp, Category.comp_id]
    change η.hom.app (K.obj.X n) = (t.hom.app K).f n
    simp [t, Functor.mapHomologicalComplexCompIso]
    rfl
  let : NatTrans.CommShift s.hom ℤ := by
    dsimp only [s, Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom]
    infer_instance
  let : NatTrans.CommShift t.hom ℤ := by dsimp only [t, Functor.isoWhiskerLeft_hom]; infer_instance
  let : NatTrans.CommShift p.hom ℤ := inferInstanceAs (NatTrans.CommShift H.mapCochainComplexPlusCompι.inv ℤ)
  let : NatTrans.CommShift (Functor.whiskerRight e k) ℤ := ht ▸ inferInstance
  exact commShift_of_faithful_whiskering e k

private theorem rightDerivedCompositeComparison_commShift_aux (η : F ⋙ G ≅ H)
    (a : F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus ⟶ H.rightDerivedFunctorPlus)
    (normalization : ∀ K : CochainComplex.Plus C,
      G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
        G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) ≫
        a.app ((DerivedCategory.Plus.Q (C := C)).obj K) =
      (DerivedCategory.Plus.Q (C := V)).map ((mapCochainComplexPlusCompNatIso F G η).hom.app K) ≫
        H.rightDerivedFunctorPlusUnit.app K)
    (acyclic : ∀ K : CochainComplex.Plus C, (∀ n, Injective (K.obj.X n)) →
      IsIso (G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K))) : NatTrans.CommShift a ℤ := by
  let FC := F.mapCochainComplexPlus
  let GC := G.mapCochainComplexPlus
  let HC := H.mapCochainComplexPlus
  let Q₀ := DerivedCategory.Plus.Q (C := C)
  let Q₁ := DerivedCategory.Plus.Q (C := D)
  let Q₂ := DerivedCategory.Plus.Q (C := V)
  let DF := F.rightDerivedFunctorPlus
  let DG := G.rightDerivedFunctorPlus
  let DH := H.rightDerivedFunctorPlus
  let L := (FC ⋙ GC) ⋙ Q₂
  let u : L ⟶ Q₀ ⋙ (DF ⋙ DG) :=
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft FC G.rightDerivedFunctorPlusUnit ≫
      (Functor.associator _ _ _).inv ≫ Functor.whiskerRight F.rightDerivedFunctorPlusUnit DG ≫
        (Functor.associator _ _ _).hom
  let b := (mapCochainComplexPlusCompNatIso F G η).hom
  have hβ : u ≫ Functor.whiskerLeft Q₀ a = Functor.whiskerRight b Q₂ ≫ H.rightDerivedFunctorPlusUnit := by
    apply NatTrans.ext
    funext K
    simp only [u, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Category.assoc, Category.id_comp, Category.comp_id]
    exact (Category.id_comp _).trans (normalization K)
  let : NatTrans.CommShift b ℤ := cochainCompositeComparison_commShift F G H η
  let : NatTrans.CommShift u ℤ := by dsimp only [u]; infer_instance
  let : NatTrans.CommShift (u ≫ Functor.whiskerLeft Q₀ a) ℤ := hβ ▸ inferInstance
  apply commShift_of_normalizedUnit Q₀ L (DF ⋙ DG) DH u a
  intro r P
  let J := (InjectiveObject.ι C).mapCochainComplexPlus
  have : (J ⋙ Q₀).EssSurj := (CochainComplex.Plus.localizerMorphism C).essSurj_of_hasRightResolutions Q₀
  let Z := (J ⋙ Q₀).objPreimage P
  let K := J.obj Z
  refine ⟨K, ⟨(J ⋙ Q₀).objObjPreimageIso P⟩, ?_⟩
  have hI (i : ℤ) : Injective ((K⟦r⟧).obj.X i) := by
    let s := (((CochainComplex.Plus.ι C).commShiftIso r).app K)
    let v := (HomologicalComplex.eval C (.up ℤ) i).mapIso s
    have h : Injective (K.obj.X (i + r)) := (Z.obj.X (i + r)).property
    exact Injective.of_iso v.symm h
  let : IsIso (F.rightDerivedFunctorPlusUnit.app (K⟦r⟧)) := isIso_rightDerivedUnit_of_injective F _
  let : IsIso (G.rightDerivedFunctorPlusUnit.app (FC.obj (K⟦r⟧))) := acyclic (K⟦r⟧) hI
  have hu : u.app (K⟦r⟧) = G.rightDerivedFunctorPlusUnit.app (FC.obj (K⟦r⟧)) ≫
      DG.map (F.rightDerivedFunctorPlusUnit.app (K⟦r⟧)) := by
    simp only [u, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, Category.comp_id]
    exact Category.id_comp _
  rw [hu]
  infer_instance

private theorem injective_after_preserving [F.PreservesInjectiveObjects] (K : CochainComplex.Plus C)
    (h : ∀ n, Injective (K.obj.X n)) :
    IsIso (G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K)) := by
  have (i : ℤ) : Injective ((F.mapCochainComplexPlus.obj K).obj.X i) := by
    change Injective (F.obj (K.obj.X i))
    let : Injective (K.obj.X i) := h i
    infer_instance
  exact isIso_rightDerivedUnit_of_injective G _

/-- The derived comparison of the two original functors with the composite
target preserves the canonical degree shifts when the first preserves injectives. -/
theorem rightDerivedCompositeComparison_commShift [F.PreservesInjectiveObjects] (η : F ⋙ G ≅ H) : NatTrans.CommShift
    (((rightDerivedCompositionIsoOfPreservesInjectives F G).symm ≪≫ rightDerivedNatIso η).hom) ℤ :=
  rightDerivedCompositeComparison_commShift_aux F G H η _
    (fun K => rightDerivedCompNatIso_normalized F G η
      (fun Z => injective_after_preserving F G _ (fun i => (Z.obj.X i).property)) K)
    (injective_after_preserving F G)

/-- The same derived comparison preserves shifts when the second functor is exact. -/
theorem rightDerivedCompositeComparisonExact_commShift [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (η : F ⋙ G ≅ H) : NatTrans.CommShift
    (((rightDerivedCompositionIsoOfExact F G).symm ≪≫ rightDerivedNatIso η).hom) ℤ :=
  rightDerivedCompositeComparison_commShift_aux F G H η _
    (fun K => rightDerivedCompNatIso_normalized F G η (fun _ => isIso_rightDerivedUnit_of_exact G _) K)
    (fun K _ => isIso_rightDerivedUnit_of_exact G _)

#print axioms rightDerivedCompositeComparison_commShift
#print axioms rightDerivedCompositeComparisonExact_commShift

end

end MumfordUpstream.DerivedCompositeShift
