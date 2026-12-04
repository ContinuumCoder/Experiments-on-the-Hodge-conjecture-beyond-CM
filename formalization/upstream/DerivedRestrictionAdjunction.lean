import Mumford.DeligneIntersectionNaturality
import Mathlib.CategoryTheory.Functor.Derived.Adjunction

/-! # Derived restriction and uniqueness of maps into a truncated direct image -/

namespace MumfordUpstream.DerivedRestrictionAdjunction

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  (G : C ⥤ D) (F : D ⥤ C) [G.Additive] [F.Additive]

private def cochainUnit (adj : G ⊣ F) : 𝟭 (CochainComplex.Plus C) ⟶
    G.mapCochainComplexPlus ⋙ F.mapCochainComplexPlus where
  app X := ⟨{ f n := adj.unit.app (X.obj.X n)
              comm' := fun i j _ => (adj.unit.naturality (X.obj.d i j)).symm }⟩
  naturality X Y f := by
    apply (CochainComplex.Plus.ι C).map_injective
    apply HomologicalComplex.Hom.ext
    funext n
    exact adj.unit.naturality (f.hom.f n)

private def cochainCounit (adj : G ⊣ F) : F.mapCochainComplexPlus ⋙ G.mapCochainComplexPlus ⟶
    𝟭 (CochainComplex.Plus D) where
  app X := ⟨{ f n := adj.counit.app (X.obj.X n)
              comm' := fun i j _ => (adj.counit.naturality (X.obj.d i j)).symm }⟩
  naturality X Y f := by
    apply (CochainComplex.Plus.ι D).map_injective
    apply HomologicalComplex.Hom.ext
    funext n
    exact adj.counit.naturality (f.hom.f n)

private def cochainAdjunction (adj : G ⊣ F) : G.mapCochainComplexPlus ⊣ F.mapCochainComplexPlus :=
  Adjunction.mkOfUnitCounit
    { unit := cochainUnit G F adj
      counit := cochainCounit G F adj
      left_triangle := by
        ext X : 2
        apply (CochainComplex.Plus.ι D).map_injective
        apply HomologicalComplex.Hom.ext
        funext n
        change G.map (adj.unit.app (X.obj.X n)) ≫ 𝟙 _ ≫ adj.counit.app (G.obj (X.obj.X n)) = _
        rw [Category.id_comp]
        exact adj.left_triangle_components (X.obj.X n)
      right_triangle := by
        ext X : 2
        apply (CochainComplex.Plus.ι C).map_injective
        apply HomologicalComplex.Hom.ext
        funext n
        change adj.unit.app (F.obj (X.obj.X n)) ≫ 𝟙 _ ≫ F.map (adj.counit.app (X.obj.X n)) = _
        rw [Category.id_comp]
        exact adj.right_triangle_components (X.obj.X n) }

variable [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] [EnoughInjectives D]
variable [PreservesFiniteLimits G] [PreservesFiniteColimits G]

set_option maxHeartbeats 1000000 in
/-- An exact left adjoint and its right adjoint give the usual adjunction
between the induced exact functor and the right derived functor. -/
def exactLeftDerivedAdjunction (adj : G ⊣ F) : G.rightDerivedFunctorPlus ⊣ F.rightDerivedFunctorPlus := by
  let L₁ := DerivedCategory.Plus.Q (C := C)
  let L₂ := DerivedCategory.Plus.Q (C := D)
  let W₁ := CochainComplex.Plus.quasiIso C
  let W₂ := CochainComplex.Plus.quasiIso D
  let RG := G.rightDerivedFunctorPlus
  let RF := F.rightDerivedFunctorPlus
  let Gc := G.mapCochainComplexPlus
  let Fc := F.mapCochainComplexPlus
  have hu : IsIso G.rightDerivedFunctorPlusUnit := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact Mumford.DeligneIntersectionComplex.isIso_rightDerivedUnit_of_exact G
  let γ : L₁ ⋙ RG ≅ Gc ⋙ L₂ := (@asIso _ _ _ _ G.rightDerivedFunctorPlusUnit hu).symm
  let α := γ.hom
  let β := F.rightDerivedFunctorPlusUnit
  have hα : RG.IsLeftDerivedFunctor α W₁ := Functor.isLeftDerivedFunctor_of_inverts W₁ RG γ
  let eα : L₁ ⋙ (RG ⋙ RF) ≅ (Gc ⋙ L₂) ⋙ RF :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight γ RF
  have hG : (RG ⋙ RF).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α RF) W₁ :=
    Functor.isLeftDerivedFunctor_of_inverts W₁ (RG ⋙ RF) eα
  have hF₀ := CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus F
  have hF : (CochainComplex.Plus.localizerMorphism D).Derives ((Fc ⋙ L₁) ⋙ RG) := by
    intro X Y f hf
    let : IsIso (((CochainComplex.Plus.localizerMorphism D).functor ⋙ Fc ⋙ L₁).map f) := hF₀ f hf
    change IsIso (RG.map (((CochainComplex.Plus.localizerMorphism D).functor ⋙ Fc ⋙ L₁).map f))
    infer_instance
  have hRF : (RF ⋙ RG).IsRightDerivedFunctor
      (Functor.whiskerRight β RG ≫ (Functor.associator _ _ _).hom) W₂ := by
    apply hF.isRightDerivedFunctor_of_isIso
    intro I
    change IsIso (RG.map (β.app ((InjectiveObject.ι D).mapCochainComplexPlus.obj I)) ≫ 𝟙 _)
    infer_instance
  exact (cochainAdjunction G F adj).derived W₁ W₂ α β

/-- The unit of the derived adjunction, evaluated on a bounded-below cochain
complex, is normalized by the original termwise adjunction unit. -/
theorem exactLeftDerivedAdjunction_unit (adj : G ⊣ F) (K : CochainComplex.Plus C) :
    let u := G.rightDerivedFunctorPlusUnit.app K
    letI : IsIso u := Mumford.DeligneIntersectionComplex.isIso_rightDerivedUnit_of_exact G K
    (exactLeftDerivedAdjunction G F adj).unit.app ((DerivedCategory.Plus.Q (C := C)).obj K) ≫
      F.rightDerivedFunctorPlus.map (inv u) =
    (DerivedCategory.Plus.Q (C := C)).map ((cochainUnit G F adj).app K) ≫
      F.rightDerivedFunctorPlusUnit.app (G.mapCochainComplexPlus.obj K) := by
  let L₁ := DerivedCategory.Plus.Q (C := C)
  let L₂ := DerivedCategory.Plus.Q (C := D)
  let W₁ := CochainComplex.Plus.quasiIso C
  let RG := G.rightDerivedFunctorPlus
  let RF := F.rightDerivedFunctorPlus
  let Gc := G.mapCochainComplexPlus
  have hu : IsIso G.rightDerivedFunctorPlusUnit := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact Mumford.DeligneIntersectionComplex.isIso_rightDerivedUnit_of_exact G
  let γ : L₁ ⋙ RG ≅ Gc ⋙ L₂ := (@asIso _ _ _ _ G.rightDerivedFunctorPlusUnit hu).symm
  let α := γ.hom
  let β := F.rightDerivedFunctorPlusUnit
  let eα : L₁ ⋙ (RG ⋙ RF) ≅ (Gc ⋙ L₂) ⋙ RF :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight γ RF
  have hG : (RG ⋙ RF).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α RF) W₁ :=
    Functor.isLeftDerivedFunctor_of_inverts W₁ (RG ⋙ RF) eα
  have h := (cochainAdjunction G F adj).derivedη_fac_app W₁ α β K
  have ha : α.app K = inv (G.rightDerivedFunctorPlusUnit.app K) := by
    apply (cancel_epi (G.rightDerivedFunctorPlusUnit.app K)).1
    rw [IsIso.hom_inv_id]
    exact γ.inv_hom_id_app K
  dsimp only
  rw [← ha]
  exact h

/-- A map into a lower truncation of a derived direct image, from another
object in the lower range, is determined by its derived restriction. -/
theorem truncDerivedPushforward_hom_ext (adj : G ⊣ F) (n : ℤ) {K : DerivedCategory.Plus C}
    [K.IsLE n] (L : DerivedCategory.Plus D)
    {f g : K ⟶ (DerivedCategory.Plus.TStructure.t.truncLE n).obj (F.rightDerivedFunctorPlus.obj L)}
    (h : G.rightDerivedFunctorPlus.map f = G.rightDerivedFunctorPlus.map g) : f = g := by
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  let p := (t.truncLEι n).app (F.rightDerivedFunctorPlus.obj L)
  let a := exactLeftDerivedAdjunction G F adj
  apply t.to_truncLE_obj_ext
  apply (a.homEquiv K L).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  change G.rightDerivedFunctorPlus.map (f ≫ p) ≫ a.counit.app L =
    G.rightDerivedFunctorPlus.map (g ≫ p) ≫ a.counit.app L
  rw [Functor.map_comp, Functor.map_comp, h]

/-- The counit of exact restriction and derived direct image preserves the
actual termwise cochain counit under the canonical exact-functor unit. -/
theorem exactLeftDerivedAdjunction_counit (adj : G ⊣ F) (K : CochainComplex.Plus D) :
    let Q₂ := DerivedCategory.Plus.Q (C := D)
    let u := G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K)
    letI : IsIso u := Mumford.DeligneIntersectionComplex.isIso_rightDerivedUnit_of_exact G _
    G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) ≫
      (exactLeftDerivedAdjunction G F adj).counit.app (Q₂.obj K) =
    inv u ≫ Q₂.map ((cochainCounit G F adj).app K) := by
  let L₁ := DerivedCategory.Plus.Q (C := C)
  let L₂ := DerivedCategory.Plus.Q (C := D)
  let W₁ := CochainComplex.Plus.quasiIso C
  let W₂ := CochainComplex.Plus.quasiIso D
  let RG := G.rightDerivedFunctorPlus
  let RF := F.rightDerivedFunctorPlus
  let Gc := G.mapCochainComplexPlus
  let Fc := F.mapCochainComplexPlus
  have hu : IsIso G.rightDerivedFunctorPlusUnit := by
    rw [NatTrans.isIso_iff_isIso_app]
    exact Mumford.DeligneIntersectionComplex.isIso_rightDerivedUnit_of_exact G
  let γ : L₁ ⋙ RG ≅ Gc ⋙ L₂ := (@asIso _ _ _ _ G.rightDerivedFunctorPlusUnit hu).symm
  let α := γ.hom
  let β := F.rightDerivedFunctorPlusUnit
  have hF₀ := CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus F
  have hF : (CochainComplex.Plus.localizerMorphism D).Derives ((Fc ⋙ L₁) ⋙ RG) := by
    intro X Y f hf
    let : IsIso (((CochainComplex.Plus.localizerMorphism D).functor ⋙ Fc ⋙ L₁).map f) := hF₀ f hf
    change IsIso (RG.map (((CochainComplex.Plus.localizerMorphism D).functor ⋙ Fc ⋙ L₁).map f))
    infer_instance
  have hRF : (RF ⋙ RG).IsRightDerivedFunctor
      (Functor.whiskerRight β RG ≫ (Functor.associator _ _ _).hom) W₂ := by
    apply hF.isRightDerivedFunctor_of_isIso
    intro I
    change IsIso (RG.map (β.app ((InjectiveObject.ι D).mapCochainComplexPlus.obj I)) ≫ 𝟙 _)
    infer_instance
  have h := (cochainAdjunction G F adj).derivedε_fac_app W₂ α β K
  have hα : α.app (Fc.obj K) = inv (G.rightDerivedFunctorPlusUnit.app (Fc.obj K)) := by
    apply (cancel_epi (G.rightDerivedFunctorPlusUnit.app (Fc.obj K))).1
    rw [IsIso.hom_inv_id]
    exact γ.inv_hom_id_app (Fc.obj K)
  dsimp only
  rw [← hα]
  exact h

#print axioms exactLeftDerivedAdjunction_counit

/-- If the sheaf-level counit is invertible, the counit for exact restriction
and derived direct image is invertible on every bounded-below derived object. -/
theorem exactLeftDerivedAdjunction_counit_isIso (adj : G ⊣ F) (h : IsIso adj.counit)
    (L : DerivedCategory.Plus D) : IsIso ((exactLeftDerivedAdjunction G F adj).counit.app L) := by
  let Q := DerivedCategory.Plus.Q (C := D)
  letI := Localization.essSurj Q (CochainComplex.Plus.quasiIso D)
  let K := Q.objPreimage L
  let e := Q.objObjPreimageIso L
  obtain ⟨n, hn⟩ := K.property
  letI : CochainComplex.IsStrictlyGE K.obj n := hn
  obtain ⟨J, _, f, hf⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  let I := (InjectiveObject.ι D).mapCochainComplexPlus.obj J
  let c := (exactLeftDerivedAdjunction G F adj).counit
  have hq : IsIso (Q.map f) := Localization.inverts Q (CochainComplex.Plus.quasiIso D) f hf
  let eI : Q.obj I ≅ L := (asIso (Q.map f)).symm ≪≫ e
  let v := F.rightDerivedFunctorPlusUnit.app I
  let w := G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj I)
  let : IsIso v := inferInstance
  let : IsIso w := Mumford.DeligneIntersectionComplex.isIso_rightDerivedUnit_of_exact G _
  let m := (cochainCounit G F adj).app I
  let t := NatIso.mapHomologicalComplex (@asIso _ _ _ _ adj.counit h) (.up ℤ)
  let : IsIso ((CochainComplex.Plus.ι D).map m) := (t.app I.obj).isIso_hom
  let : IsIso m := isIso_of_reflects_iso m (CochainComplex.Plus.ι D)
  have he : G.rightDerivedFunctorPlus.map v ≫ c.app (Q.obj I) = inv w ≫ Q.map m :=
    exactLeftDerivedAdjunction_counit G F adj I
  have : IsIso (G.rightDerivedFunctorPlus.map v ≫ c.app (Q.obj I)) := he ▸ inferInstance
  have : IsIso (c.app (Q.obj I)) :=
    IsIso.of_isIso_comp_left (G.rightDerivedFunctorPlus.map v) (c.app (Q.obj I))
  exact IsIso.of_isIso_fac_left (c.naturality eI.hom)

#print axioms exactLeftDerivedAdjunction_counit_isIso

#print axioms exactLeftDerivedAdjunction
#print axioms exactLeftDerivedAdjunction_unit
#print axioms truncDerivedPushforward_hom_ext

end

end MumfordUpstream.DerivedRestrictionAdjunction
