import Mumford.DeligneIntersectionComplex

/-!
# Homeomorphism invariance of the rational Deligne complex
-/

namespace Mumford.DeligneIntersectionComplex

open CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

local instance naturalityRationalHasSheafify (X : TopCat.{0}) :
    HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ) := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{0} ℚ)) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance naturalityRationalHasDerivedCategory (X : TopCat.{0}) :
    HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _

abbrev rationalSheafPushforward {U X : TopCat.{0}} (j : U ⟶ X) :=
  TopCat.Sheaf.pushforward (ModuleCat.{0} ℚ) j

local instance rationalSheafPushforwardAdditive {U X : TopCat.{0}} (j : U ⟶ X) :
    (rationalSheafPushforward j).Additive where
  map_add := by
    intro A B f g
    apply Sheaf.hom_ext
    apply NatTrans.ext
    rfl

def rationalSheafPushforwardCompIso {U X Y : TopCat.{0}} (f : U ⟶ X) (g : X ⟶ Y) :
    rationalSheafPushforward f ⋙ rationalSheafPushforward g ≅ rationalSheafPushforward (f ≫ g) :=
  Iso.refl _

/-- Pushforward along a homeomorphism is an equivalence on the actual sites. -/
def rationalSheafPushforwardEquivalence {X Y : TopCat.{0}} (e : X ≅ Y) :
    RationalSheaves X ≌ RationalSheaves Y :=
  CategoryTheory.Equivalence.mk (rationalSheafPushforward e.hom) (rationalSheafPushforward e.inv)
    ((Iso.refl (𝟭 _)) ≪≫ eqToIso (congrArg rationalSheafPushforward e.hom_inv_id.symm) ≪≫
      (rationalSheafPushforwardCompIso e.hom e.inv).symm)
    (rationalSheafPushforwardCompIso e.inv e.hom ≪≫
      eqToIso (congrArg rationalSheafPushforward e.inv_hom_id))

local instance rationalSheafPushforwardIsEquivalence {X Y : TopCat.{0}} (e : X ≅ Y) :
    (rationalSheafPushforward e.hom).IsEquivalence :=
  (rationalSheafPushforwardEquivalence e).isEquivalence_functor

/-- The underived whole-space sections comparison respects composition. -/
theorem rationalGlobalSections_pushforwardIso_hom_app_comp {U X Y : TopCat.{0}} (f : U ⟶ X)
    (g : X ⟶ Y) (A : RationalSheaves U) :
    (rationalGlobalSections_pushforwardIso g).hom.app ((rationalSheafPushforward f).obj A) ≫
      (rationalGlobalSections_pushforwardIso f).hom.app A =
    (rationalGlobalSections Y).map ((rationalSheafPushforwardCompIso f g).hom.app A) ≫
      (rationalGlobalSections_pushforwardIso (f ≫ g)).hom.app A := by
  let B := (rationalSheafPushforward f).obj A
  let C := (rationalSheafPushforward g).obj B
  let a := (rationalGlobalSections_topIso Y).hom.app C
  let b := (rationalGlobalSections_topIso X).inv.app B
  let c := (rationalGlobalSections_topIso X).hom.app B
  let d := (rationalGlobalSections_topIso U).inv.app A
  have h₁ : (rationalGlobalSections_pushforwardIso g).hom.app B = a ≫ b := by
    change a ≫ 𝟙 _ ≫ b = a ≫ b
    exact congrArg (a ≫ ·) (Category.id_comp b)
  have h₂ : (rationalGlobalSections_pushforwardIso f).hom.app A = c ≫ d := by
    change c ≫ 𝟙 _ ≫ d = c ≫ d
    exact congrArg (c ≫ ·) (Category.id_comp d)
  have h₃ : (rationalGlobalSections_pushforwardIso (f ≫ g)).hom.app A = a ≫ d := by
    change a ≫ 𝟙 _ ≫ d = a ≫ d
    exact congrArg (a ≫ ·) (Category.id_comp d)
  rw [h₁, h₂, h₃]
  change (a ≫ b) ≫ (c ≫ d) = (rationalGlobalSections Y).map (𝟙 C) ≫ (a ≫ d)
  have hbc : b ≫ c = 𝟙 _ := (rationalGlobalSections_topIso X).inv_hom_id_app B
  calc
    (a ≫ b) ≫ (c ≫ d) = a ≫ (b ≫ (c ≫ d)) := Category.assoc _ _ _
    _ = a ≫ ((b ≫ c) ≫ d) := congrArg (a ≫ ·) (Category.assoc _ _ _).symm
    _ = a ≫ (𝟙 _ ≫ d) := congrArg (fun x => a ≫ (x ≫ d)) hbc
    _ = a ≫ d := congrArg (a ≫ ·) (Category.id_comp _)
    _ = 𝟙 _ ≫ (a ≫ d) := (Category.id_comp _).symm
    _ = (rationalGlobalSections Y).map (𝟙 C) ≫ (a ≫ d) :=
      congrArg (· ≫ (a ≫ d)) ((rationalGlobalSections Y).map_id C).symm

private abbrev rationalConstantAdj (X : TopCat.{0}) :=
  constantSheafΓAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ)

private abbrev rationalConstantUnit (X : TopCat.{0}) :
    ModuleCat.of ℚ ℚ ⟶ (rationalGlobalSections X).obj (constantRationalSheaf X) :=
  (rationalConstantAdj X).unit.app (ModuleCat.of ℚ ℚ)

/-- The constant-sheaf map is adjoint to the comparison on whole-space sections. -/
def rationalConstantSheafMap {X Y : TopCat.{0}} (f : X ⟶ Y) :
    constantRationalSheaf Y ⟶ (rationalSheafPushforward f).obj (constantRationalSheaf X) :=
  ((rationalConstantAdj Y).homEquiv _ _).symm
    (rationalConstantUnit X ≫ (rationalGlobalSections_pushforwardIso f).inv.app (constantRationalSheaf X))

@[reassoc]
private theorem rationalConstantSheafMap_unit {X Y : TopCat.{0}} (f : X ⟶ Y) :
    rationalConstantUnit Y ≫ (rationalGlobalSections Y).map (rationalConstantSheafMap f) =
      rationalConstantUnit X ≫ (rationalGlobalSections_pushforwardIso f).inv.app (constantRationalSheaf X) := by
  exact (Adjunction.homEquiv_unit (rationalConstantAdj Y) _ _ _).symm.trans (Equiv.apply_symm_apply _ _)

private theorem rationalGlobalSections_pushforwardIso_inv_app_comp {U X Y : TopCat.{0}}
    (f : U ⟶ X) (g : X ⟶ Y) (A : RationalSheaves U) :
    (rationalGlobalSections_pushforwardIso f).inv.app A ≫
      (rationalGlobalSections_pushforwardIso g).inv.app ((rationalSheafPushforward f).obj A) ≫
      (rationalGlobalSections Y).map ((rationalSheafPushforwardCompIso f g).hom.app A) =
    (rationalGlobalSections_pushforwardIso (f ≫ g)).inv.app A := by
  let p := (rationalGlobalSections_pushforwardIso f).app A
  let q := (rationalGlobalSections_pushforwardIso g).app ((rationalSheafPushforward f).obj A)
  let r := (rationalGlobalSections_pushforwardIso (f ≫ g)).app A
  let s := (rationalGlobalSections Y).map ((rationalSheafPushforwardCompIso f g).hom.app A)
  have h : q.hom ≫ p.hom = s ≫ r.hom := rationalGlobalSections_pushforwardIso_hom_app_comp f g A
  change p.inv ≫ q.inv ≫ s = r.inv
  calc
    _ = (p.inv ≫ q.inv ≫ s) ≫ r.hom ≫ r.inv := by simp
    _ = p.inv ≫ q.inv ≫ (s ≫ r.hom) ≫ r.inv := by simp only [Category.assoc]
    _ = p.inv ≫ q.inv ≫ (q.hom ≫ p.hom) ≫ r.inv := congrArg (fun x => p.inv ≫ q.inv ≫ x ≫ r.inv) h.symm
    _ = r.inv := by simp [Category.assoc]

/-- Pullback of the constant rational sheaf is compatible with composition. -/
theorem rationalConstantSheafMap_comp {U X Y : TopCat.{0}} (f : U ⟶ X) (g : X ⟶ Y) :
    rationalConstantSheafMap g ≫ (rationalSheafPushforward g).map (rationalConstantSheafMap f) ≫
        (rationalSheafPushforwardCompIso f g).hom.app (constantRationalSheaf U) =
      rationalConstantSheafMap (f ≫ g) := by
  let ΓX := rationalGlobalSections X
  let ΓY := rationalGlobalSections Y
  let P := rationalSheafPushforward g
  let κ := rationalConstantSheafMap f
  let ρ := (rationalGlobalSections_pushforwardIso g).inv
  let A := constantRationalSheaf U
  let B := constantRationalSheaf X
  let L := (rationalSheafPushforward f).obj A
  let s := (rationalSheafPushforwardCompIso f g).hom.app A
  apply ((rationalConstantAdj Y).homEquiv (ModuleCat.of ℚ ℚ) _).injective
  suffices h : rationalConstantUnit Y ≫ ΓY.map (rationalConstantSheafMap g ≫ P.map κ ≫ s) =
      rationalConstantUnit Y ≫ ΓY.map (rationalConstantSheafMap (f ≫ g)) by
    exact (Adjunction.homEquiv_unit (rationalConstantAdj Y) _ _ _).trans
      (h.trans (Adjunction.homEquiv_unit (rationalConstantAdj Y) _ _ _).symm)
  have hn : ρ.app B ≫ ΓY.map (P.map κ) = ΓX.map κ ≫ ρ.app L := (ρ.naturality κ).symm
  rw [ΓY.map_comp, ΓY.map_comp, rationalConstantSheafMap_unit_assoc, ← Category.assoc (ρ.app B), hn]
  rw [Category.assoc, rationalConstantSheafMap_unit_assoc f, rationalConstantSheafMap_unit]
  exact congrArg (rationalConstantUnit U ≫ ·)
    (rationalGlobalSections_pushforwardIso_inv_app_comp f g A)

private theorem rationalConstantSheafMap_of_eq_id {X : TopCat.{0}} (f : X ⟶ X) (hf : f = 𝟙 X) :
    rationalConstantSheafMap f ≫
      (eqToIso (congrArg rationalSheafPushforward hf)).hom.app (constantRationalSheaf X) =
    𝟙 (constantRationalSheaf X) := by
  subst f
  let A := constantRationalSheaf X
  let Γ := rationalGlobalSections X
  let a := (rationalGlobalSections_topIso X).app A
  have h : (rationalGlobalSections_pushforwardIso (𝟙 X)).inv.app A = 𝟙 (Γ.obj A) := by
    change a.hom ≫ 𝟙 _ ≫ a.inv = 𝟙 (Γ.obj A)
    exact (congrArg (a.hom ≫ ·) (Category.id_comp _)).trans a.hom_inv_id
  suffices rationalConstantSheafMap (𝟙 X) = 𝟙 A by
    change rationalConstantSheafMap (𝟙 X) ≫ 𝟙 A = 𝟙 A
    exact (Category.comp_id _).trans this
  apply ((rationalConstantAdj X).homEquiv (ModuleCat.of ℚ ℚ) A).injective
  suffices h' : rationalConstantUnit X ≫ Γ.map (rationalConstantSheafMap (𝟙 X)) =
      rationalConstantUnit X ≫ Γ.map (𝟙 A) by
    exact (Adjunction.homEquiv_unit (rationalConstantAdj X) _ _ _).trans
      (h'.trans (Adjunction.homEquiv_unit (rationalConstantAdj X) _ _ _).symm)
  exact (rationalConstantSheafMap_unit (𝟙 X)).trans
    (congrArg (rationalConstantUnit X ≫ ·) (h.trans (Γ.map_id A).symm))

private def rationalConstantSheafInverse {X Y : TopCat.{0}} (e : X ≅ Y) :
    (rationalSheafPushforward e.hom).obj (constantRationalSheaf X) ⟶ constantRationalSheaf Y :=
  (rationalSheafPushforward e.hom).map (rationalConstantSheafMap e.inv) ≫
    (rationalSheafPushforwardCompIso e.inv e.hom).hom.app (constantRationalSheaf Y) ≫
    (eqToIso (congrArg rationalSheafPushforward e.inv_hom_id)).hom.app (constantRationalSheaf Y)

private theorem rationalConstantSheafMap_inverse {X Y : TopCat.{0}} (e : X ≅ Y) :
    rationalConstantSheafMap e.hom ≫ rationalConstantSheafInverse e = 𝟙 (constantRationalSheaf Y) := by
  let a := rationalConstantSheafMap e.hom
  let b := (rationalSheafPushforward e.hom).map (rationalConstantSheafMap e.inv)
  let c := (rationalSheafPushforwardCompIso e.inv e.hom).hom.app (constantRationalSheaf Y)
  let d := (eqToIso (congrArg rationalSheafPushforward e.inv_hom_id)).hom.app (constantRationalSheaf Y)
  change a ≫ b ≫ c ≫ d = 𝟙 (constantRationalSheaf Y)
  have h : a ≫ b ≫ c = rationalConstantSheafMap (e.inv ≫ e.hom) := rationalConstantSheafMap_comp _ _
  exact ((congrArg (a ≫ ·) (Category.assoc b c d).symm).trans
    (Category.assoc a (b ≫ c) d).symm).trans
    ((congrArg (· ≫ d) h).trans (rationalConstantSheafMap_of_eq_id _ e.inv_hom_id))

/-- Pushforward along a homeomorphism preserves the constant sheaf. -/
def rationalSheafPushforwardConstantIso {X Y : TopCat.{0}} (e : X ≅ Y) :
    (rationalSheafPushforward e.hom).obj (constantRationalSheaf X) ≅ constantRationalSheaf Y := by
  let a := rationalConstantSheafMap e.hom
  let b := rationalConstantSheafInverse e
  have h : a ≫ b = 𝟙 _ := rationalConstantSheafMap_inverse e
  haveI : Mono b := by
    let P := rationalSheafPushforward e.hom
    let a' := rationalConstantSheafMap e.inv
    let b' := rationalConstantSheafInverse e.symm
    have hh : a' ≫ b' = 𝟙 _ := rationalConstantSheafMap_inverse e.symm
    have hh' : P.map a' ≫ P.map b' = 𝟙 _ :=
      (P.map_comp a' b').symm.trans ((congrArg (P.map) hh).trans (P.map_id _))
    have : Mono (P.map a') := mono_of_mono_fac hh'
    let c := (rationalSheafPushforwardCompIso e.inv e.hom).app (constantRationalSheaf Y)
    let d := (eqToIso (congrArg rationalSheafPushforward e.inv_hom_id)).app (constantRationalSheaf Y)
    change Mono (P.map a' ≫ c.hom ≫ d.hom)
    have : Mono (c.hom ≫ d.hom) := mono_comp c.hom d.hom
    exact mono_comp _ _
  refine ⟨b, a, ?_, h⟩
  exact (cancel_mono b).1 ((Category.assoc b a b).trans
    ((congrArg (b ≫ ·) h).trans ((Category.comp_id b).trans (Category.id_comp b).symm)))

section DerivedComposition

variable {C D E : Type*} [Category C] [Category D] [Category E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
  [EnoughInjectives C]

open Functor CochainComplex.Plus

/-- A bounded-below complex of injectives computes the derived functor. -/
theorem isIso_rightDerivedUnit_of_injective (F : C ⥤ D) [F.Additive]
    (K : CochainComplex.Plus C) [∀ n, Injective (K.obj.X n)] :
    IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  simp only [F.rightDerivedFunctorPlusUnit_app]
  infer_instance

/-- Exact functors compute their bounded-below right derived functors on any complex. -/
theorem isIso_rightDerivedUnit_of_exact (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : CochainComplex.Plus C) : IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
  have hF : (CochainComplex.Plus.quasiIso C).IsInvertedBy
      (F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) := by
    intro A B f hf
    change QuasiIso f.hom at hf
    let := hf
    change IsIso ((DerivedCategory.Plus.Q (C := D)).map (F.mapCochainComplexPlus.map f))
    apply Localization.inverts (DerivedCategory.Plus.Q (C := D)) (CochainComplex.Plus.quasiIso D)
    change QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map f.hom)
    infer_instance
  have := Functor.isIso_of_isRightDerivedFunctor_of_inverts F.rightDerivedFunctorPlus
    F.rightDerivedFunctorPlusUnit hF
  infer_instance

variable [EnoughInjectives D]

private def mapCochainComplexPlusCompIso (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive] :
    (F ⋙ G).mapCochainComplexPlus ≅ F.mapCochainComplexPlus ⋙ G.mapCochainComplexPlus :=
  Iso.refl _

private def rightDerivedCompositionUnit (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive] :
    (F ⋙ G).mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q ⟶
      DerivedCategory.Plus.Q ⋙ (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus) :=
  (isoWhiskerRight (mapCochainComplexPlusCompIso F G) _).hom ≫
    (Functor.associator _ _ _).hom ≫ whiskerLeft _ G.rightDerivedFunctorPlusUnit ≫
    (Functor.associator _ _ _).inv ≫ whiskerRight F.rightDerivedFunctorPlusUnit _ ≫
    (Functor.associator _ _ _).hom

/-- The bounded-below derived composition comparison for functors for which
the terms of a bounded-below injective resolution compute the second derived functor. -/
private def rightDerivedCompositionIso (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
    (h : ∀ K : CochainComplex.Plus (InjectiveObject C),
      IsIso (G.rightDerivedFunctorPlusUnit.app
        (F.mapCochainComplexPlus.obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj K)))) :
    (F ⋙ G).rightDerivedFunctorPlus ≅ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus := by
  let α := rightDerivedCompositionUnit F G
  haveI := (localizerMorphism_derives_mapCochainComplexPlus (F ⋙ G)).isRightDerivedFunctor_of_isIso α
    (by intro K; dsimp [α, rightDerivedCompositionUnit]; have := h K; infer_instance)
  exact Functor.rightDerivedUnique _ _ (F ⋙ G).rightDerivedFunctorPlusUnit α (quasiIso C)

/-- The bounded-below right-derived composition when the first functor preserves injectives. -/
def rightDerivedCompositionIsoOfPreservesInjectives (F : C ⥤ D) (G : D ⥤ E)
    [F.Additive] [G.Additive] [F.PreservesInjectiveObjects] :
    (F ⋙ G).rightDerivedFunctorPlus ≅ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  rightDerivedCompositionIso F G fun K => by
    have (n : ℤ) : Injective ((F.mapCochainComplexPlus.obj
        ((InjectiveObject.ι C).mapCochainComplexPlus.obj K)).obj.X n) := by
      change Injective (F.obj (K.obj.X n).obj)
      infer_instance
    exact isIso_rightDerivedUnit_of_injective G _

/-- The right-derived composition comparison when the second functor is exact. -/
def rightDerivedCompositionIsoOfExact (F : C ⥤ D) (G : D ⥤ E)
    [F.Additive] [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    (F ⋙ G).rightDerivedFunctorPlus ≅ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  rightDerivedCompositionIso F G fun _ => isIso_rightDerivedUnit_of_exact G _

omit [EnoughInjectives D] in
private def mapCochainComplexPlusNatIso {F G : C ⥤ D} [F.Additive] [G.Additive] (e : F ≅ G) :
    F.mapCochainComplexPlus ≅ G.mapCochainComplexPlus := by
  let ι := CochainComplex.Plus.ι C
  let eC := F.mapCochainComplexPlusCompι ≪≫
    isoWhiskerLeft ι (NatIso.mapHomologicalComplex e (.up ℤ)) ≪≫
    G.mapCochainComplexPlusCompι.symm
  exact ((CochainComplex.Plus.fullyFaithfulι D).whiskeringRight
    (CochainComplex.Plus C)).preimageIso eC

omit [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] [EnoughInjectives D] in
private theorem mapCochainComplexPlusNatIso_hom_f {F G : C ⥤ D} [F.Additive] [G.Additive]
    (e : F ≅ G) (K : CochainComplex.Plus C) (i : ℤ) :
    ((mapCochainComplexPlusNatIso e).hom.app K).hom.f i = e.hom.app (K.obj.X i) := by
  change 𝟙 _ ≫ e.hom.app (K.obj.X i) ≫ 𝟙 _ = _
  simp

omit [EnoughInjectives D] in
/-- A natural isomorphism induces an isomorphism of bounded-below right-derived functors. -/
def rightDerivedNatIso {F G : C ⥤ D} [F.Additive] [G.Additive] (e : F ≅ G) :
    F.rightDerivedFunctorPlus ≅ G.rightDerivedFunctorPlus :=
  Functor.rightDerivedNatIso _ _ F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlusUnit
    (quasiIso C) (isoWhiskerRight (mapCochainComplexPlusNatIso e) DerivedCategory.Plus.Q)

omit [EnoughInjectives D] in
@[reassoc]
private theorem rightDerivedNatIso_normalized {F G : C ⥤ D} [F.Additive] [G.Additive] (e : F ≅ G)
    (K : CochainComplex.Plus C) :
    F.rightDerivedFunctorPlusUnit.app K ≫
      (rightDerivedNatIso e).hom.app ((DerivedCategory.Plus.Q (C := C)).obj K) =
    (DerivedCategory.Plus.Q (C := D)).map ((mapCochainComplexPlusNatIso e).hom.app K) ≫
      G.rightDerivedFunctorPlusUnit.app K :=
  Functor.rightDerivedNatTrans_app F.rightDerivedFunctorPlus G.rightDerivedFunctorPlus
    F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlusUnit (quasiIso C)
    (isoWhiskerRight (mapCochainComplexPlusNatIso e) DerivedCategory.Plus.Q).hom K

@[reassoc]
private theorem rightDerivedCompositionIso_normalized (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
    (h : ∀ K : CochainComplex.Plus (InjectiveObject C),
      IsIso (G.rightDerivedFunctorPlusUnit.app
        (F.mapCochainComplexPlus.obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj K))))
    (K : CochainComplex.Plus C) :
    (F ⋙ G).rightDerivedFunctorPlusUnit.app K ≫
      (rightDerivedCompositionIso F G h).hom.app ((DerivedCategory.Plus.Q (C := C)).obj K) =
    (DerivedCategory.Plus.Q (C := E)).map ((mapCochainComplexPlusCompIso F G).hom.app K) ≫
      G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
      G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) := by
  have hc : (F ⋙ G).rightDerivedFunctorPlusUnit.app K ≫
      (rightDerivedCompositionIso F G h).hom.app ((DerivedCategory.Plus.Q (C := C)).obj K) =
      (rightDerivedCompositionUnit F G).app K := by
    let α := rightDerivedCompositionUnit F G
    have := (localizerMorphism_derives_mapCochainComplexPlus (F ⋙ G)).isRightDerivedFunctor_of_isIso α
      (by intro L; dsimp [α, rightDerivedCompositionUnit]; have := h L; infer_instance)
    exact (Functor.rightDerivedNatTrans_app (F ⋙ G).rightDerivedFunctorPlus
      (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus)
      (F ⋙ G).rightDerivedFunctorPlusUnit α (quasiIso C) (𝟙 _) K).trans (Category.id_comp _)
  rw [hc]
  simp only [rightDerivedCompositionUnit, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.comp_id]

/-- Normalization of an exact second functor's derived composition. -/
@[reassoc]
theorem rightDerivedCompositionOfExact_unit_app (F : C ⥤ D) (G : D ⥤ E)
    [F.Additive] [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (K : CochainComplex.Plus C) :
    (F ⋙ G).rightDerivedFunctorPlusUnit.app K ≫
      (rightDerivedCompositionIsoOfExact F G).hom.app ((DerivedCategory.Plus.Q (C := C)).obj K) =
    G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
      G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) := by
  have h := rightDerivedCompositionIso_normalized F G (fun _ => isIso_rightDerivedUnit_of_exact G _) K
  change _ = (DerivedCategory.Plus.Q (C := E)).map (𝟙 _) ≫
    G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
      G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) at h
  let Q := DerivedCategory.Plus.Q (C := E)
  let f := G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
    G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K)
  exact h.trans ((congrArg (· ≫ f) (Q.map_id _)).trans (Category.id_comp f))

/-- Normalization of derived composition with an injective-preserving first functor. -/
@[reassoc]
theorem rightDerivedCompositionOfPreservesInjectives_unit_app (F : C ⥤ D) (G : D ⥤ E)
    [F.Additive] [G.Additive] [F.PreservesInjectiveObjects] (K : CochainComplex.Plus C) :
    (F ⋙ G).rightDerivedFunctorPlusUnit.app K ≫
      (rightDerivedCompositionIsoOfPreservesInjectives F G).hom.app ((DerivedCategory.Plus.Q (C := C)).obj K) =
    G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
      G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) := by
  have h := rightDerivedCompositionIso_normalized F G (fun L => by
    have (i : ℤ) : Injective ((F.mapCochainComplexPlus.obj
        ((InjectiveObject.ι C).mapCochainComplexPlus.obj L)).obj.X i) := by
      change Injective (F.obj (L.obj.X i).obj)
      infer_instance
    exact isIso_rightDerivedUnit_of_injective G _) K
  change _ = (DerivedCategory.Plus.Q (C := E)).map (𝟙 _) ≫
    G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
      G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) at h
  let Q := DerivedCategory.Plus.Q (C := E)
  let f := G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
    G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K)
  exact h.trans ((congrArg (· ≫ f) (Q.map_id _)).trans (Category.id_comp f))

/-- Deriving the identity transformation leaves the canonical unit unchanged. -/
@[reassoc]
theorem rightDerivedNatIso_refl_unit_app (F : C ⥤ D) [F.Additive] (K : CochainComplex.Plus C) :
    F.rightDerivedFunctorPlusUnit.app K ≫
      (rightDerivedNatIso (Iso.refl F)).hom.app ((DerivedCategory.Plus.Q (C := C)).obj K) =
    F.rightDerivedFunctorPlusUnit.app K := by
  have h := rightDerivedNatIso_normalized (Iso.refl F) K
  have he : (mapCochainComplexPlusNatIso (Iso.refl F)).hom.app K = 𝟙 _ := by
    apply (CochainComplex.Plus.ι D).map_injective
    apply HomologicalComplex.Hom.ext
    funext n
    change ((mapCochainComplexPlusNatIso (Iso.refl F)).hom.app K).hom.f n = 𝟙 _
    exact mapCochainComplexPlusNatIso_hom_f (Iso.refl F) K n
  rw [he] at h
  let Q := DerivedCategory.Plus.Q (C := D)
  let f := F.rightDerivedFunctorPlusUnit.app K
  exact h.trans ((congrArg (· ≫ f) (Q.map_id _)).trans (Category.id_comp f))

/-- The cochain comparison induced by a natural isomorphism of functor composites. -/
def mapCochainComplexPlusCompNatIso (F : C ⥤ D) (G : D ⥤ E) {H : C ⥤ E}
    [F.Additive] [G.Additive] [H.Additive] (η : F ⋙ G ≅ H) :
    F.mapCochainComplexPlus ⋙ G.mapCochainComplexPlus ≅ H.mapCochainComplexPlus :=
  (mapCochainComplexPlusCompIso F G).symm ≪≫ mapCochainComplexPlusNatIso η

omit [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
  [EnoughInjectives C] [EnoughInjectives D] in
theorem mapCochainComplexPlusCompNatIso_hom_f (F : C ⥤ D) (G : D ⥤ E) {H : C ⥤ E}
    [F.Additive] [G.Additive] [H.Additive] (η : F ⋙ G ≅ H) (K : CochainComplex.Plus C) (i : ℤ) :
    ((mapCochainComplexPlusCompNatIso F G η).hom.app K).hom.f i = η.hom.app (K.obj.X i) := by
  change 𝟙 _ ≫ ((mapCochainComplexPlusNatIso η).hom.app K).hom.f i = _
  rw [Category.id_comp, mapCochainComplexPlusNatIso_hom_f]

/-- The derived comparison of a natural isomorphism out of a composite retains
the corresponding termwise comparison on the localization of a cochain complex. -/
theorem rightDerivedCompNatIso_normalized (F : C ⥤ D) (G : D ⥤ E) {H : C ⥤ E}
    [F.Additive] [G.Additive] [H.Additive] (η : F ⋙ G ≅ H)
    (h : ∀ L : CochainComplex.Plus (InjectiveObject C),
      IsIso (G.rightDerivedFunctorPlusUnit.app
        (F.mapCochainComplexPlus.obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj L))))
    (K : CochainComplex.Plus C) :
    G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
      G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) ≫
      (((rightDerivedCompositionIso F G h).symm ≪≫ rightDerivedNatIso η).hom.app
        ((DerivedCategory.Plus.Q (C := C)).obj K)) =
    (DerivedCategory.Plus.Q (C := E)).map ((mapCochainComplexPlusCompNatIso F G η).hom.app K) ≫
      H.rightDerivedFunctorPlusUnit.app K := by
  let Q := DerivedCategory.Plus.Q (C := E)
  let P := (DerivedCategory.Plus.Q (C := C)).obj K
  let m := (mapCochainComplexPlusCompIso F G).app K
  let c := (rightDerivedCompositionIso F G h).app P
  let r := (rightDerivedNatIso η).hom.app P
  let a := G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K)
  let b := G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K)
  let u := (F ⋙ G).rightDerivedFunctorPlusUnit.app K
  let v := H.rightDerivedFunctorPlusUnit.app K
  let w := (mapCochainComplexPlusNatIso η).hom.app K
  change a ≫ b ≫ c.inv ≫ r = Q.map (m.inv ≫ w) ≫ v
  have hc : u ≫ c.hom = Q.map m.hom ≫ a ≫ b :=
    rightDerivedCompositionIso_normalized F G h K
  have hr : u ≫ r = Q.map w ≫ v := rightDerivedNatIso_normalized η K
  rw [← cancel_epi (Q.map m.hom)]
  calc
    Q.map m.hom ≫ a ≫ b ≫ c.inv ≫ r = (u ≫ c.hom) ≫ c.inv ≫ r := by
      rw [hc]
      simp only [Category.assoc]
    _ = u ≫ r := by simp
    _ = Q.map w ≫ v := hr
    _ = Q.map m.hom ≫ Q.map (m.inv ≫ w) ≫ v := by
      rw [← Category.assoc, ← Q.map_comp, m.hom_inv_id_assoc]

omit [EnoughInjectives D] in
private theorem derivedComparisonSquareAtInjectives (F : C ⥤ C) (G : C ⥤ D)
    [F.Additive] [G.Additive] [F.PreservesInjectiveObjects]
    (θ : F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus ≅ G.rightDerivedFunctorPlus)
    (τ : F.rightDerivedFunctorPlus ⋙ F.rightDerivedFunctorPlus ≅ 𝟭 _)
    (α : F.mapCochainComplexPlus ⋙ G.mapCochainComplexPlus ≅ G.mapCochainComplexPlus)
    (β : F.mapCochainComplexPlus ⋙ F.mapCochainComplexPlus ≅ 𝟭 _)
    (hθ : ∀ K : CochainComplex.Plus C,
      G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
        G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) ≫
        θ.hom.app ((DerivedCategory.Plus.Q (C := C)).obj K) =
      (DerivedCategory.Plus.Q (C := D)).map (α.hom.app K) ≫ G.rightDerivedFunctorPlusUnit.app K)
    (hτ : ∀ K : CochainComplex.Plus C,
      F.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
        F.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) ≫
        τ.hom.app ((DerivedCategory.Plus.Q (C := C)).obj K) =
      (DerivedCategory.Plus.Q (C := C)).map (β.hom.app K))
    (hαβ : ∀ K : CochainComplex.Plus C, α.hom.app (F.mapCochainComplexPlus.obj K) ≫ α.hom.app K =
      G.mapCochainComplexPlus.map (β.hom.app K))
    (K : CochainComplex.Plus C) [∀ i, Injective (K.obj.X i)] :
    θ.hom.app (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.Q (C := C)).obj K)) ≫
      θ.hom.app ((DerivedCategory.Plus.Q (C := C)).obj K) =
      G.rightDerivedFunctorPlus.map (τ.hom.app ((DerivedCategory.Plus.Q (C := C)).obj K)) := by
  let Fc := F.mapCochainComplexPlus
  let Gc := G.mapCochainComplexPlus
  let R := F.rightDerivedFunctorPlus
  let S := G.rightDerivedFunctorPlus
  let Q := DerivedCategory.Plus.Q (C := C)
  let Q' := DerivedCategory.Plus.Q (C := D)
  let L := Fc.obj K
  let M := Fc.obj L
  let P := Q.obj K
  let u := F.rightDerivedFunctorPlusUnit
  let v := G.rightDerivedFunctorPlusUnit
  have hL (i : ℤ) : Injective (L.obj.X i) := by
    change Injective (F.obj (K.obj.X i))
    infer_instance
  have hM (i : ℤ) : Injective (M.obj.X i) := by
    change Injective (F.obj (L.obj.X i))
    infer_instance
  have := isIso_rightDerivedUnit_of_injective F K
  have := isIso_rightDerivedUnit_of_injective F L
  have := isIso_rightDerivedUnit_of_injective G M
  have hnat : S.map (R.map (u.app K)) ≫ θ.hom.app (R.obj P) =
      θ.hom.app (Q.obj L) ≫ S.map (u.app K) := θ.hom.naturality (u.app K)
  have hv : Q'.map (Gc.map (β.hom.app K)) ≫ v.app K = v.app M ≫ S.map (Q.map (β.hom.app K)) :=
    v.naturality (β.hom.app K)
  have ht : u.app L ≫ R.map (u.app K) ≫ τ.hom.app P = Q.map (β.hom.app K) := hτ K
  change θ.hom.app (R.obj P) ≫ θ.hom.app P = S.map (τ.hom.app P)
  rw [← cancel_epi (v.app M ≫ S.map (u.app L) ≫ S.map (R.map (u.app K)))]
  calc
    _ = v.app M ≫ S.map (u.app L) ≫ θ.hom.app (Q.obj L) ≫ S.map (u.app K) ≫ θ.hom.app P := by
      simpa only [Category.assoc] using congrArg
        (fun f => v.app M ≫ S.map (u.app L) ≫ (f ≫ θ.hom.app P)) hnat
    _ = Q'.map (α.hom.app L) ≫ v.app L ≫ S.map (u.app K) ≫ θ.hom.app P := by
      simpa only [Category.assoc] using congrArg (· ≫ S.map (u.app K) ≫ θ.hom.app P) (hθ L)
    _ = Q'.map (α.hom.app L) ≫ Q'.map (α.hom.app K) ≫ v.app K := by rw [hθ K]
    _ = Q'.map (Gc.map (β.hom.app K)) ≫ v.app K := by
      rw [← Category.assoc, ← Q'.map_comp, hαβ]
    _ = v.app M ≫ S.map (Q.map (β.hom.app K)) := hv
    _ = _ := by rw [← ht, S.map_comp, S.map_comp, Category.assoc]; simp only [Category.assoc]

private def boundedSingle (A : C) (n : ℤ) : CochainComplex.Plus C :=
  ⟨(CochainComplex.singleFunctor C n).obj A, ⟨n, inferInstance⟩⟩

private def boundedSingleTransport (F : C ⥤ D) [F.Additive] {A : C} {B : D} (a : F.obj A ≅ B) (n : ℤ) :
    F.mapCochainComplexPlus.obj (boundedSingle A n) ≅ boundedSingle B n :=
  (CochainComplex.Plus.fullyFaithfulι D).preimageIso
    ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) n).app A ≪≫
      (CochainComplex.singleFunctor D n).mapIso a)

omit [EnoughInjectives D] in
/-- An exact functor carries a derived single-degree complex to the corresponding single-degree complex. -/
def rightDerivedSingleTransport (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] {A : C} {B : D} (a : F.obj A ≅ B) (n : ℤ) :
    F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C n).obj A) ≅
      (DerivedCategory.Plus.singleFunctor D n).obj B := by
  have := isIso_rightDerivedUnit_of_exact F (boundedSingle A n)
  exact (asIso (F.rightDerivedFunctorPlusUnit.app (boundedSingle A n))).symm ≪≫
    (DerivedCategory.Plus.Q (C := D)).mapIso (boundedSingleTransport F a n)

omit [EnoughInjectives D] in
private theorem rightDerivedSingleTransport_normalized (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] {A : C} {B : D} (a : F.obj A ≅ B) (n : ℤ) :
    F.rightDerivedFunctorPlusUnit.app (boundedSingle A n) ≫ (rightDerivedSingleTransport F a n).hom =
      (DerivedCategory.Plus.Q (C := D)).map (boundedSingleTransport F a n).hom := by
  let u := F.rightDerivedFunctorPlusUnit.app (boundedSingle A n)
  have := isIso_rightDerivedUnit_of_exact F (boundedSingle A n)
  let t := (DerivedCategory.Plus.Q (C := D)).map (boundedSingleTransport F a n).hom
  change u ≫ inv u ≫ t = t
  exact IsIso.hom_inv_id_assoc u t

omit [HasDerivedCategory C] [EnoughInjectives C] in
private theorem boundedSingleTransport_square (F : C ⥤ C) [F.Additive] (A : C)
    (a : F.obj A ≅ A) (s : F ⋙ F ≅ 𝟭 C)
    (h : F.map a.hom ≫ a.hom = s.hom.app A) (n : ℤ) :
    let K := boundedSingle A n
    let b := (boundedSingleTransport F a n).hom
    F.mapCochainComplexPlus.map b ≫ b = (mapCochainComplexPlusCompNatIso F F s).hom.app K := by
  let K := boundedSingle A n
  let b := (boundedSingleTransport F a n).hom
  let J := CochainComplex.singleFunctor C n
  let x : K.obj.X n ≅ A := HomologicalComplex.singleObjXSelf (.up ℤ) n A
  let y := HomologicalComplex.singleObjXSelf (.up ℤ) n (F.obj A)
  have hb : b.hom.f n = F.map x.hom ≫ a.hom ≫ x.inv := by
    let b₀ := ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) n).hom.app A).f n
    let b₁ := (J.map a.hom).f n
    change b₀ ≫ b₁ = F.map x.hom ≫ a.hom ≫ x.inv
    have h₀ : b₀ = F.map x.hom ≫ y.inv := HomologicalComplex.singleMapHomologicalComplex_hom_app_self F _ _ _
    have h₁ : b₁ = y.hom ≫ a.hom ≫ x.inv := HomologicalComplex.single_map_f_self _ _ _
    rw [h₀, h₁]
    exact (Category.assoc _ _ _).trans (congrArg (F.map x.hom ≫ ·)
      ((Category.assoc y.inv y.hom (a.hom ≫ x.inv)).symm.trans
        ((congrArg (· ≫ (a.hom ≫ x.inv)) y.inv_hom_id).trans (Category.id_comp _))))
  apply (CochainComplex.Plus.ι C).map_injective
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi : i = n
  · subst i
    change F.map (b.hom.f n) ≫ b.hom.f n = ((mapCochainComplexPlusCompNatIso F F s).hom.app K).hom.f n
    rw [mapCochainComplexPlusCompNatIso_hom_f, hb]
    have hs : F.map (F.map x.hom) ≫ s.hom.app A = s.hom.app (K.obj.X n) ≫ x.hom :=
      s.hom.naturality x.hom
    simp only [Functor.map_comp, Category.assoc]
    rw [← Category.assoc (F.map x.inv) (F.map x.hom), ← F.map_comp, x.inv_hom_id, F.map_id,
      Category.id_comp, ← Category.assoc (F.map a.hom) a.hom, h, ← Category.assoc, hs]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · apply (HomologicalComplex.isZero_single_obj_X (.up ℤ) n A i hi).eq_of_tgt

omit [EnoughInjectives D] in
private theorem rightDerived_isLE_of_exact (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (P : DerivedCategory.Plus C) (n : ℤ) [P.IsLE n] : (F.rightDerivedFunctorPlus.obj P).IsLE n := by
  let QC := DerivedCategory.Plus.Q (C := C)
  let QD := DerivedCategory.Plus.Q (C := D)
  have := Localization.essSurj QC (quasiIso C)
  let K := QC.objPreimage P
  let e := QC.objObjPreimageIso P
  have hK : K.obj.IsLE n := by
    apply (DerivedCategory.isLE_Q_obj_iff _ _).mp
    change (DerivedCategory.Plus.ι.obj (QC.obj K)).IsLE n
    exact (DerivedCategory.Plus.isLE_ι_obj_iff _ _).mpr
      (DerivedCategory.Plus.TStructure.t.isLE_of_iso e.symm n)
  let K' := F.mapCochainComplexPlus.obj K
  have hK' : K'.obj.IsLE n := by
    rw [CochainComplex.isLE_iff]
    intro i hi
    exact ((CochainComplex.isLE_iff _ _).mp hK i hi).map F
  have hQK' : (QD.obj K').IsLE n := by
    apply (DerivedCategory.Plus.isLE_ι_obj_iff _ _).mp
    change (DerivedCategory.Q.obj K'.obj).IsLE n
    exact (DerivedCategory.isLE_Q_obj_iff _ _).mpr hK'
  have := isIso_rightDerivedUnit_of_exact F K
  let ψ : QD.obj K' ≅ F.rightDerivedFunctorPlus.obj P :=
    asIso (F.rightDerivedFunctorPlusUnit.app K) ≪≫ F.rightDerivedFunctorPlus.mapIso e
  exact DerivedCategory.Plus.TStructure.t.isLE_of_iso ψ n

private theorem derivedRectangleSquareAtInjective (F : C ⥤ C) (G : D ⥤ D) (J : C ⥤ D)
    [F.Additive] [G.Additive] [J.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (r : J.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus ≅
      F.rightDerivedFunctorPlus ⋙ J.rightDerivedFunctorPlus)
    (u : F.rightDerivedFunctorPlus ⋙ F.rightDerivedFunctorPlus ≅ 𝟭 _)
    (v : G.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus ≅ 𝟭 _)
    (α : J.mapCochainComplexPlus ⋙ G.mapCochainComplexPlus ≅
      F.mapCochainComplexPlus ⋙ J.mapCochainComplexPlus)
    (β : F.mapCochainComplexPlus ⋙ F.mapCochainComplexPlus ≅ 𝟭 _)
    (γ : G.mapCochainComplexPlus ⋙ G.mapCochainComplexPlus ≅ 𝟭 _)
    (K : CochainComplex.Plus C) [∀ n, Injective (K.obj.X n)]
    (hr : ∀ L : CochainComplex.Plus C,
      G.rightDerivedFunctorPlusUnit.app (J.mapCochainComplexPlus.obj L) ≫
        G.rightDerivedFunctorPlus.map (J.rightDerivedFunctorPlusUnit.app L) ≫
        r.hom.app ((DerivedCategory.Plus.Q (C := C)).obj L) =
      (DerivedCategory.Plus.Q (C := D)).map (α.hom.app L) ≫
        J.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj L) ≫
        J.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app L))
    (hu : F.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
      F.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) ≫
      u.hom.app ((DerivedCategory.Plus.Q (C := C)).obj K) =
      (DerivedCategory.Plus.Q (C := C)).map (β.hom.app K))
    (hv : G.rightDerivedFunctorPlusUnit.app (G.mapCochainComplexPlus.obj (J.mapCochainComplexPlus.obj K)) ≫
      G.rightDerivedFunctorPlus.map (G.rightDerivedFunctorPlusUnit.app (J.mapCochainComplexPlus.obj K)) ≫
      v.hom.app ((DerivedCategory.Plus.Q (C := D)).obj (J.mapCochainComplexPlus.obj K)) =
      (DerivedCategory.Plus.Q (C := D)).map (γ.hom.app (J.mapCochainComplexPlus.obj K)))
    (hα : G.mapCochainComplexPlus.map (α.hom.app K) ≫
      α.hom.app (F.mapCochainComplexPlus.obj K) ≫ J.mapCochainComplexPlus.map (β.hom.app K) =
      γ.hom.app (J.mapCochainComplexPlus.obj K)) :
    let P := (DerivedCategory.Plus.Q (C := C)).obj K
    G.rightDerivedFunctorPlus.map (r.hom.app P) ≫
      r.hom.app (F.rightDerivedFunctorPlus.obj P) ≫
      J.rightDerivedFunctorPlus.map (u.hom.app P) =
      v.hom.app (J.rightDerivedFunctorPlus.obj P) := by
  let Fc := F.mapCochainComplexPlus
  let Gc := G.mapCochainComplexPlus
  let Jc := J.mapCochainComplexPlus
  let RF := F.rightDerivedFunctorPlus
  let RG := G.rightDerivedFunctorPlus
  let RJ := J.rightDerivedFunctorPlus
  let Q := DerivedCategory.Plus.Q (C := C)
  let Q' := DerivedCategory.Plus.Q (C := D)
  let f := F.rightDerivedFunctorPlusUnit
  let g := G.rightDerivedFunctorPlusUnit
  let j := J.rightDerivedFunctorPlusUnit
  let P := Q.obj K
  let L := Fc.obj K
  let M := Jc.obj K
  have hj : IsIso (j.app K) := isIso_rightDerivedUnit_of_injective J K
  have hg₁ : IsIso (g.app M) := isIso_rightDerivedUnit_of_exact G M
  have hg₂ : IsIso (g.app (Gc.obj M)) := isIso_rightDerivedUnit_of_exact G (Gc.obj M)
  let p := g.app (Gc.obj M)
  let q := RG.map (g.app M)
  let s := RG.map (RG.map (j.app K))
  have hp : IsIso p := hg₂
  have hq : IsIso q := RG.map_isIso (g.app M)
  have hs : IsIso s := RG.map_isIso (RG.map (j.app K))
  have hr₁ : g.app M ≫ RG.map (j.app K) ≫ r.hom.app P =
      Q'.map (α.hom.app K) ≫ j.app L ≫ RJ.map (f.app K) := hr K
  have hr₂ : g.app (Jc.obj L) ≫ RG.map (j.app L) ≫ r.hom.app (Q.obj L) =
      Q'.map (α.hom.app L) ≫ j.app (Fc.obj L) ≫ RJ.map (f.app L) := hr L
  have hg : Q'.map (Gc.map (α.hom.app K)) ≫ g.app (Jc.obj L) =
      p ≫ RG.map (Q'.map (α.hom.app K)) := g.naturality (α.hom.app K)
  have hnat : RG.map (RJ.map (f.app K)) ≫ r.hom.app (RF.obj P) =
      r.hom.app (Q.obj L) ≫ RJ.map (RF.map (f.app K)) := r.hom.naturality (f.app K)
  have huf : f.app L ≫ RF.map (f.app K) ≫ u.hom.app P = Q.map (β.hom.app K) := hu
  have hjnat : Q'.map (Jc.map (β.hom.app K)) ≫ j.app K =
      j.app (Fc.obj L) ≫ RJ.map (Q.map (β.hom.app K)) := j.naturality (β.hom.app K)
  have hvg : p ≫ q ≫ v.hom.app (Q'.obj M) = Q'.map (γ.hom.app M) := hv
  have hvnat : s ≫ v.hom.app (RJ.obj P) = v.hom.app (Q'.obj M) ≫ j.app K :=
    v.hom.naturality (j.app K)
  change RG.map (r.hom.app P) ≫ r.hom.app (RF.obj P) ≫ RJ.map (u.hom.app P) = v.hom.app (RJ.obj P)
  rw [← cancel_epi (p ≫ q ≫ s)]
  calc
    _ = p ≫ RG.map (g.app M ≫ RG.map (j.app K) ≫ r.hom.app P) ≫
        r.hom.app (RF.obj P) ≫ RJ.map (u.hom.app P) := by
      simp only [q, s, RG.map_comp, Category.assoc]
    _ = p ≫ RG.map (Q'.map (α.hom.app K)) ≫ RG.map (j.app L) ≫ RG.map (RJ.map (f.app K)) ≫
        r.hom.app (RF.obj P) ≫ RJ.map (u.hom.app P) := by rw [hr₁, RG.map_comp, RG.map_comp, Category.assoc, Category.assoc]
    _ = Q'.map (Gc.map (α.hom.app K)) ≫ g.app (Jc.obj L) ≫ RG.map (j.app L) ≫ r.hom.app (Q.obj L) ≫
        RJ.map (RF.map (f.app K)) ≫ RJ.map (u.hom.app P) := by
      rw [← Category.assoc p, ← hg, Category.assoc]
      simpa only [Category.assoc] using congrArg
        (fun z => Q'.map (Gc.map (α.hom.app K)) ≫ g.app (Jc.obj L) ≫ RG.map (j.app L) ≫
          z ≫ RJ.map (u.hom.app P)) hnat
    _ = Q'.map (Gc.map (α.hom.app K)) ≫ Q'.map (α.hom.app L) ≫ j.app (Fc.obj L) ≫
        RJ.map (f.app L ≫ RF.map (f.app K) ≫ u.hom.app P) := by
      simpa only [Category.assoc, RJ.map_comp] using congrArg
        (fun z => Q'.map (Gc.map (α.hom.app K)) ≫ z ≫ RJ.map (RF.map (f.app K)) ≫ RJ.map (u.hom.app P)) hr₂
    _ = Q'.map (Gc.map (α.hom.app K) ≫ α.hom.app L ≫ Jc.map (β.hom.app K)) ≫ j.app K := by
      rw [huf, ← hjnat]
      simp only [Q'.map_comp, Category.assoc]
    _ = Q'.map (γ.hom.app M) ≫ j.app K := by rw [hα]
    _ = p ≫ q ≫ s ≫ v.hom.app (RJ.obj P) := by
      rw [← hvg]
      simpa only [Category.assoc] using congrArg (fun z => p ≫ q ≫ z) hvnat.symm
    _ = _ := by simp only [Category.assoc]

/-- The derived comparison of a functorial rectangle is normalized by the
corresponding termwise cochain comparison and the canonical units. -/
theorem derivedRectangleNormalization (F : C ⥤ C) (G : D ⥤ D) (J : C ⥤ D)
    [F.Additive] [G.Additive] [J.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] [F.PreservesInjectiveObjects]
    (η : J ⋙ G ≅ F ⋙ J) (K : CochainComplex.Plus C) :
    let r := (rightDerivedCompositionIsoOfExact J G).symm ≪≫
      rightDerivedNatIso η ≪≫ rightDerivedCompositionIsoOfPreservesInjectives F J
    let α : J.mapCochainComplexPlus ⋙ G.mapCochainComplexPlus ≅
      F.mapCochainComplexPlus ⋙ J.mapCochainComplexPlus := mapCochainComplexPlusCompNatIso J G η
    G.rightDerivedFunctorPlusUnit.app (J.mapCochainComplexPlus.obj K) ≫
      G.rightDerivedFunctorPlus.map (J.rightDerivedFunctorPlusUnit.app K) ≫
      r.hom.app ((DerivedCategory.Plus.Q (C := C)).obj K) =
    (DerivedCategory.Plus.Q (C := D)).map (α.hom.app K) ≫
      J.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
      J.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) := by
  let Q := DerivedCategory.Plus.Q (C := D)
  let P := (DerivedCategory.Plus.Q (C := C)).obj K
  let b := ((rightDerivedCompositionIsoOfExact J G).symm ≪≫ rightDerivedNatIso η).hom.app P
  let c := (rightDerivedCompositionIsoOfPreservesInjectives F J).hom.app P
  let u := G.rightDerivedFunctorPlusUnit.app (J.mapCochainComplexPlus.obj K)
  let v := G.rightDerivedFunctorPlus.map (J.rightDerivedFunctorPlusUnit.app K)
  let w := Q.map ((mapCochainComplexPlusCompNatIso J G η).hom.app K)
  let x := (F ⋙ J).rightDerivedFunctorPlusUnit.app K
  let y := J.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K)
  let z := J.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K)
  have hb : u ≫ v ≫ b = w ≫ x :=
    rightDerivedCompNatIso_normalized J G η (fun _ => isIso_rightDerivedUnit_of_exact G _) K
  have hc : x ≫ c = y ≫ z := by
    have hc' := rightDerivedCompositionIso_normalized F J (fun L => by
      have (i : ℤ) : Injective ((F.mapCochainComplexPlus.obj
          ((InjectiveObject.ι C).mapCochainComplexPlus.obj L)).obj.X i) := by
        change Injective (F.obj (L.obj.X i).obj)
        infer_instance
      exact isIso_rightDerivedUnit_of_injective J _) K
    change x ≫ c = Q.map (𝟙 _) ≫ y ≫ z at hc'
    rw [Q.map_id, Category.id_comp] at hc'
    exact hc'
  let a := (rightDerivedCompositionIsoOfExact J G).inv.app P
  let h := (rightDerivedNatIso η).hom.app P
  change u ≫ v ≫ (a ≫ h ≫ c) = w ≫ y ≫ z
  rw [← Category.assoc a]
  change u ≫ v ≫ (b ≫ c) = w ≫ y ≫ z
  rw [← Category.assoc v, ← Category.assoc u, hb, Category.assoc, hc]

end DerivedComposition

local instance naturalityRationalModuleDerivedCategory : HasDerivedCategory (ModuleCat.{0} ℚ) :=
  HasDerivedCategory.standard _

abbrev derivedRationalPushforward {X Y : TopCat.{0}} (j : X ⟶ Y) :=
  (rationalSheafPushforward j).rightDerivedFunctorPlus

/-- Two composites of derived pushforwards agree for a commutative square
whose horizontal arrows are homeomorphisms. -/
def derivedRationalPushforwardSquareIso {U X V Y : TopCat.{0}}
    (j : U ⟶ X) (k : V ⟶ Y) (u : U ≅ V) (e : X ≅ Y)
    (comm : j ≫ e.hom = u.hom ≫ k) :
    derivedRationalPushforward j ⋙ derivedRationalPushforward e.hom ≅
      derivedRationalPushforward u.hom ⋙ derivedRationalPushforward k :=
  (rightDerivedCompositionIsoOfExact (rationalSheafPushforward j)
    (rationalSheafPushforward e.hom)).symm ≪≫
  rightDerivedNatIso (rationalSheafPushforwardCompIso j e.hom ≪≫
    eqToIso (congrArg rationalSheafPushforward comm) ≪≫
    (rationalSheafPushforwardCompIso u.hom k).symm) ≪≫
  rightDerivedCompositionIsoOfPreservesInjectives (rationalSheafPushforward u.hom)
    (rationalSheafPushforward k)

def derivedRationalPushforwardConstantIso {U V : TopCat.{0}} (u : U ≅ V) :
    (derivedRationalPushforward u.hom).obj (constantRationalComplex U) ≅ constantRationalComplex V :=
  rightDerivedSingleTransport (rationalSheafPushforward u.hom) (rationalSheafPushforwardConstantIso u) 0

local instance naturalityRationalGlobalSectionsRightAdjoint (X : TopCat.{0}) :
    (rationalGlobalSections X).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ)).isRightAdjoint

local instance naturalityRationalGlobalSectionsAdditive (X : TopCat.{0}) :
    (rationalGlobalSections X).Additive := Functor.additive_of_preserves_binary_products _

def derivedRationalGlobalSectionsPushforwardIso {X Y : TopCat.{0}} (e : X ≅ Y) :
    derivedRationalPushforward e.hom ⋙ derivedRationalGlobalSections Y ≅
      derivedRationalGlobalSections X :=
  (rightDerivedCompositionIsoOfPreservesInjectives (rationalSheafPushforward e.hom)
    (rationalGlobalSections Y)).symm ≪≫ rightDerivedNatIso (rationalGlobalSections_pushforwardIso e.hom)

/-- The derived pushforward of a homeomorphism is an equivalence on bounded-below complexes. -/
def derivedRationalPushforwardEquivalence {X Y : TopCat.{0}} (e : X ≅ Y) :
    DerivedCategory.Plus (RationalSheaves X) ≌ DerivedCategory.Plus (RationalSheaves Y) := by
  let F := rationalSheafPushforward e.hom
  let G := rationalSheafPushforward e.inv
  letI : G.IsEquivalence := (rationalSheafPushforwardEquivalence e.symm).isEquivalence_functor
  let η := (rightDerivedCompositionIsoOfPreservesInjectives F G).symm ≪≫
    rightDerivedNatIso (rationalSheafPushforwardCompIso e.hom e.inv ≪≫
      eqToIso (congrArg rationalSheafPushforward e.hom_inv_id)) ≪≫ rightDerivedPushforwardIdIso X
  let ε := (rightDerivedCompositionIsoOfPreservesInjectives G F).symm ≪≫
    rightDerivedNatIso (rationalSheafPushforwardCompIso e.inv e.hom ≪≫
      eqToIso (congrArg rationalSheafPushforward e.inv_hom_id)) ≪≫ rightDerivedPushforwardIdIso Y
  exact CategoryTheory.Equivalence.mk F.rightDerivedFunctorPlus G.rightDerivedFunctorPlus η.symm ε

/-- Derived pushforward along a homeomorphism commutes with the standard upper truncation. -/
def derivedRationalPushforwardTruncLEIso {X Y : TopCat.{0}} (e : X ≅ Y)
    (K : DerivedCategory.Plus (RationalSheaves X)) (n : ℤ) :
    (derivedRationalPushforward e.hom).obj ((DerivedCategory.Plus.TStructure.t.truncLE n).obj K) ≅
      (DerivedCategory.Plus.TStructure.t.truncLE n).obj ((derivedRationalPushforward e.hom).obj K) := by
  let E := derivedRationalPushforwardEquivalence e
  let F := E.functor
  let G := E.inverse
  let tX := DerivedCategory.Plus.TStructure.t (C := RationalSheaves X)
  let tY := DerivedCategory.Plus.TStructure.t (C := RationalSheaves Y)
  let A := (tX.truncLE n).obj K
  let B := (tY.truncLE n).obj (F.obj K)
  let p : A ⟶ K := (tX.truncLEι n).app K
  let q : B ⟶ F.obj K := (tY.truncLEι n).app (F.obj K)
  letI : A.IsLE n := inferInstanceAs (((tX.truncLE n).obj K).IsLE n)
  letI : B.IsLE n := inferInstanceAs (((tY.truncLE n).obj (F.obj K)).IsLE n)
  letI : (F.obj A).IsLE n := rightDerived_isLE_of_exact (rationalSheafPushforward e.hom) A n
  letI : (rationalSheafPushforward e.inv).IsEquivalence :=
    (rationalSheafPushforwardEquivalence e.symm).isEquivalence_functor
  letI : (G.obj B).IsLE n := rightDerived_isLE_of_exact (rationalSheafPushforward e.inv) B n
  let α : F.obj A ⟶ B := tY.liftTruncLE (F.map p) n
  let β₀ : G.obj B ⟶ A := tX.liftTruncLE (G.map q ≫ E.unitIso.inv.app K) n
  let β : B ⟶ F.obj A := E.counitIso.inv.app B ≫ F.map β₀
  have hα : α ≫ q = F.map p := tY.liftTruncLE_ι _ _
  have hβ₀ : β₀ ≫ p = G.map q ≫ E.unitIso.inv.app K := tX.liftTruncLE_ι _ _
  have hβ : β ≫ F.map p = q := by
    change (E.counitIso.inv.app B ≫ F.map β₀) ≫ F.map p = q
    rw [Category.assoc, ← F.map_comp, hβ₀, F.map_comp, ← Category.assoc]
    change (E.counitIso.inv.app B ≫ (E.inverse ⋙ E.functor).map q) ≫
      E.functor.map (E.unitIso.inv.app K) = q
    rw [← E.counitIso.inv.naturality q]
    have he : E.counitIso.inv.app (F.obj K) ≫ F.map (E.unitIso.inv.app K) = 𝟙 (F.obj K) :=
      (Iso.inv_eq_inv (F.mapIso (E.unitIso.app K) ≪≫ E.counitIso.app (F.obj K))
        (Iso.refl (F.obj K))).mpr (E.functor_unitIso_comp K)
    rw [Category.assoc, he]
    exact Category.comp_id q
  change F.obj A ≅ B
  refine ⟨α, β, ?_, ?_⟩
  · let l : A ⟶ A := F.preimage (α ≫ β)
    have hl : F.map l = α ≫ β := F.map_preimage _
    have hl' : l ≫ p = 𝟙 A ≫ p := by
      apply F.map_injective
      rw [F.map_comp, hl, Category.assoc, hβ, hα, Category.id_comp]
    have he : l = 𝟙 A := tX.to_truncLE_obj_ext hl'
    rw [← hl, he, F.map_id]
  · apply tY.to_truncLE_obj_ext
    change (β ≫ α) ≫ q = 𝟙 B ≫ q
    rw [Category.assoc, hα, hβ, Category.id_comp]

@[reassoc]
theorem derivedRationalPushforwardTruncLEIso_hom_comp_ι {X Y : TopCat.{0}} (e : X ≅ Y)
    (K : DerivedCategory.Plus (RationalSheaves X)) (n : ℤ) :
    (derivedRationalPushforwardTruncLEIso e K n).hom ≫
        ((DerivedCategory.Plus.TStructure.t (C := RationalSheaves Y)).truncLEι n).app
          ((derivedRationalPushforward e.hom).obj K) =
      (derivedRationalPushforward e.hom).map
        (((DerivedCategory.Plus.TStructure.t (C := RationalSheaves X)).truncLEι n).app K) := by
  let F := derivedRationalPushforward e.hom
  let tX := DerivedCategory.Plus.TStructure.t (C := RationalSheaves X)
  let tY := DerivedCategory.Plus.TStructure.t (C := RationalSheaves Y)
  let p := (tX.truncLEι n).app K
  have : (F.obj ((tX.truncLE n).obj K)).IsLE n :=
    rightDerived_isLE_of_exact (rationalSheafPushforward e.hom) _ _
  let α := tY.liftTruncLE (F.map p) n
  change α ≫ (tY.truncLEι n).app (F.obj K) = F.map p
  exact tY.liftTruncLE_ι _ _

/-- The upper-truncation comparison is natural on the whole derived category. -/
def derivedRationalPushforwardTruncLENatIso {X Y : TopCat.{0}} (e : X ≅ Y) (n : ℤ) :
    (DerivedCategory.Plus.TStructure.t (C := RationalSheaves X)).truncLE n ⋙
      derivedRationalPushforward e.hom ≅
    derivedRationalPushforward e.hom ⋙
      (DerivedCategory.Plus.TStructure.t (C := RationalSheaves Y)).truncLE n := by
  let F := derivedRationalPushforward e.hom
  let tX := DerivedCategory.Plus.TStructure.t (C := RationalSheaves X)
  let tY := DerivedCategory.Plus.TStructure.t (C := RationalSheaves Y)
  refine NatIso.ofComponents (fun K => derivedRationalPushforwardTruncLEIso e K n) ?_
  intro K L f
  have : (F.obj ((tX.truncLE n).obj K)).IsLE n :=
    rightDerived_isLE_of_exact (rationalSheafPushforward e.hom) _ _
  let αK := (derivedRationalPushforwardTruncLEIso e K n).hom
  let αL := (derivedRationalPushforwardTruncLEIso e L n).hom
  change F.map ((tX.truncLE n).map f) ≫ αL = αK ≫ (tY.truncLE n).map (F.map f)
  apply tY.to_truncLE_obj_ext
  change (F.map ((tX.truncLE n).map f) ≫ αL) ≫ (tY.truncLEι n).app (F.obj L) =
    (αK ≫ (tY.truncLE n).map (F.map f)) ≫ (tY.truncLEι n).app (F.obj L)
  have hK : αK ≫ (tY.truncLEι n).app (F.obj K) = F.map ((tX.truncLEι n).app K) :=
    derivedRationalPushforwardTruncLEIso_hom_comp_ι e K n
  have hL : αL ≫ (tY.truncLEι n).app (F.obj L) = F.map ((tX.truncLEι n).app L) :=
    derivedRationalPushforwardTruncLEIso_hom_comp_ι e L n
  have hx : (tX.truncLE n).map f ≫ (tX.truncLEι n).app L = (tX.truncLEι n).app K ≫ f :=
    (tX.truncLEι n).naturality f
  have hy : (tY.truncLE n).map (F.map f) ≫ (tY.truncLEι n).app (F.obj L) =
      (tY.truncLEι n).app (F.obj K) ≫ F.map f := (tY.truncLEι n).naturality (F.map f)
  rw [Category.assoc, hL, ← F.map_comp, hx, F.map_comp, Category.assoc, hy, ← Category.assoc, hK]

/-- Upper truncation preserves the square-identity datum of a derived homeomorphism. -/
theorem derivedRationalPushforwardTruncLEIso_square {X : TopCat.{0}} (e : X ≅ X)
    (τ : derivedRationalPushforward e.hom ⋙ derivedRationalPushforward e.hom ≅ 𝟭 _)
    (K : DerivedCategory.Plus (RationalSheaves X)) (n : ℤ) :
    (derivedRationalPushforward e.hom).map (derivedRationalPushforwardTruncLEIso e K n).hom ≫
      (derivedRationalPushforwardTruncLEIso e ((derivedRationalPushforward e.hom).obj K) n).hom ≫
      ((DerivedCategory.Plus.TStructure.t (C := RationalSheaves X)).truncLE n).map (τ.hom.app K) =
      τ.hom.app (((DerivedCategory.Plus.TStructure.t (C := RationalSheaves X)).truncLE n).obj K) := by
  let F := derivedRationalPushforward e.hom
  let t := DerivedCategory.Plus.TStructure.t (C := RationalSheaves X)
  let A := (t.truncLE n).obj K
  let α := (derivedRationalPushforwardTruncLEIso e K n).hom
  let β := (derivedRationalPushforwardTruncLEIso e (F.obj K) n).hom
  let p := (t.truncLEι n).app K
  let q := (t.truncLEι n).app (F.obj K)
  let r := (t.truncLEι n).app (F.obj (F.obj K))
  have : (F.obj A).IsLE n := rightDerived_isLE_of_exact (rationalSheafPushforward e.hom) A n
  have : (F.obj (F.obj A)).IsLE n :=
    rightDerived_isLE_of_exact (rationalSheafPushforward e.hom) (F.obj A) n
  change F.map α ≫ β ≫ (t.truncLE n).map (τ.hom.app K) = τ.hom.app A
  apply t.to_truncLE_obj_ext
  change (F.map α ≫ β ≫ (t.truncLE n).map (τ.hom.app K)) ≫ p = τ.hom.app A ≫ p
  have hα : α ≫ q = F.map p := derivedRationalPushforwardTruncLEIso_hom_comp_ι e K n
  have hβ : β ≫ r = F.map q := derivedRationalPushforwardTruncLEIso_hom_comp_ι e (F.obj K) n
  have hτ : (t.truncLE n).map (τ.hom.app K) ≫ p = r ≫ τ.hom.app K :=
    (t.truncLEι n).naturality (τ.hom.app K)
  simp only [Category.assoc, hτ]
  rw [← Category.assoc β r, hβ, ← Category.assoc, ← F.map_comp, hα]
  exact τ.hom.naturality p

/-- The square-identity datum induced by a topological involution. -/
private def rationalSheafPushforwardSelfCompIdIso {X : TopCat.{0}} (e : X ≅ X)
    (he : e.hom ≫ e.hom = 𝟙 X) :
    rationalSheafPushforward e.hom ⋙ rationalSheafPushforward e.hom ≅ rationalSheafPushforward (𝟙 X) :=
  rationalSheafPushforwardCompIso e.hom e.hom ≪≫ eqToIso (congrArg rationalSheafPushforward he)

private theorem rationalSheafPushforwardConstantIso_square {X : TopCat.{0}} (e : X ≅ X)
    (he : e.hom ≫ e.hom = 𝟙 X) :
    let P := rationalSheafPushforward e.hom
    let a := (rationalSheafPushforwardConstantIso e).hom
    P.map a ≫ a = (rationalSheafPushforwardSelfCompIdIso e he).hom.app (constantRationalSheaf X) := by
  let P := rationalSheafPushforward e.hom
  let A := constantRationalSheaf X
  let c := rationalSheafPushforwardConstantIso e
  let s := (rationalSheafPushforwardSelfCompIdIso e he).hom.app A
  let a := c.hom
  let b := c.inv
  have hInv : e.inv = e.hom := (cancel_epi e.hom).1 (e.hom_inv_id.trans he.symm)
  have ha : a = P.map b ≫ s := by
    change P.map (rationalConstantSheafMap e.inv) ≫
      (rationalSheafPushforwardCompIso e.inv e.hom).hom.app A ≫
      (eqToIso (congrArg rationalSheafPushforward e.inv_hom_id)).hom.app A =
        P.map (rationalConstantSheafMap e.hom) ≫
        ((rationalSheafPushforwardCompIso e.hom e.hom).hom.app A ≫
          (eqToIso (congrArg rationalSheafPushforward he)).hom.app A)
    have hc (g : X ⟶ X) (h : g = e.hom) (hg : g ≫ e.hom = 𝟙 X) :
        P.map (rationalConstantSheafMap g) ≫
          (rationalSheafPushforwardCompIso g e.hom).hom.app A ≫
          (eqToIso (congrArg rationalSheafPushforward hg)).hom.app A =
        P.map (rationalConstantSheafMap e.hom) ≫
          ((rationalSheafPushforwardCompIso e.hom e.hom).hom.app A ≫
            (eqToIso (congrArg rationalSheafPushforward he)).hom.app A) := by
      subst g
      rfl
    exact hc _ hInv e.inv_hom_id
  change P.map a ≫ a = s
  calc
    _ = P.map a ≫ (P.map b ≫ s) := congrArg (P.map a ≫ ·) ha
    _ = (P.map a ≫ P.map b) ≫ s := (Category.assoc _ _ _).symm
    _ = P.map (a ≫ b) ≫ s := congrArg (· ≫ s) (P.map_comp a b).symm
    _ = s := (congrArg (fun k => P.map k ≫ s) c.hom_inv_id).trans
      ((congrArg (· ≫ s) (P.map_id _)).trans (Category.id_comp s))

def derivedRationalPushforwardSelfCompIdIso {X : TopCat.{0}} (e : X ≅ X)
    (he : e.hom ≫ e.hom = 𝟙 X) :
    derivedRationalPushforward e.hom ⋙ derivedRationalPushforward e.hom ≅ 𝟭 _ :=
  ((rightDerivedCompositionIsoOfExact (rationalSheafPushforward e.hom)
    (rationalSheafPushforward e.hom)).symm ≪≫
  rightDerivedNatIso (rationalSheafPushforwardSelfCompIdIso e he)) ≪≫ rightDerivedPushforwardIdIso X

private def rationalSheafPushforwardSelfCompCochainIso {X : TopCat.{0}} (e : X ≅ X)
    (he : e.hom ≫ e.hom = 𝟙 X) :
    (rationalSheafPushforward e.hom).mapCochainComplexPlus ⋙
      (rationalSheafPushforward e.hom).mapCochainComplexPlus ≅ 𝟭 _ :=
  mapCochainComplexPlusCompNatIso _ _ (rationalSheafPushforwardSelfCompIdIso e he)

private theorem rationalSheafPushforwardSelfCompCochainIso_hom_f {X : TopCat.{0}} (e : X ≅ X)
    (he : e.hom ≫ e.hom = 𝟙 X) (K : CochainComplex.Plus (RationalSheaves X)) (i : ℤ) :
    ((rationalSheafPushforwardSelfCompCochainIso e he).hom.app K).hom.f i =
      (rationalSheafPushforwardSelfCompIdIso e he).hom.app (K.obj.X i) :=
  mapCochainComplexPlusCompNatIso_hom_f _ _ (rationalSheafPushforwardSelfCompIdIso e he) K i

private theorem derivedRationalPushforwardSelfCompIdIso_normalized {X : TopCat.{0}} (e : X ≅ X)
    (he : e.hom ≫ e.hom = 𝟙 X) (K : CochainComplex.Plus (RationalSheaves X)) :
    let F := rationalSheafPushforward e.hom
    let Q := DerivedCategory.Plus.Q (C := RationalSheaves X)
    F.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
      F.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) ≫
      (derivedRationalPushforwardSelfCompIdIso e he).hom.app (Q.obj K) =
    Q.map ((rationalSheafPushforwardSelfCompCochainIso e he).hom.app K) := by
  let C := RationalSheaves X
  let F := rationalSheafPushforward e.hom
  let M := rationalSheafPushforward (𝟙 X)
  let σ := (rightDerivedCompositionIsoOfExact F F).symm ≪≫
    rightDerivedNatIso (rationalSheafPushforwardSelfCompIdIso e he)
  let Q := DerivedCategory.Plus.Q (C := C)
  let κ := (rightDerivedPushforwardIdIso X).hom.app (Q.obj K)
  let u := F.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K)
  let v := F.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K)
  let s := σ.hom.app (Q.obj K)
  let z := Q.map ((rationalSheafPushforwardSelfCompCochainIso e he).hom.app K)
  let m := M.rightDerivedFunctorPlusUnit.app K
  have h : u ≫ v ≫ s = z ≫ m := rightDerivedCompNatIso_normalized F F
    (rationalSheafPushforwardSelfCompIdIso e he) (fun _ => isIso_rightDerivedUnit_of_exact F _) K
  have h' : m ≫ κ = 𝟙 (Q.obj K) := rightDerivedPushforwardIdIso_normalized X K
  change u ≫ v ≫ (s ≫ κ) = z
  calc
    _ = u ≫ ((v ≫ s) ≫ κ) := congrArg (u ≫ ·) (Category.assoc v s κ).symm
    _ = (u ≫ v ≫ s) ≫ κ := (Category.assoc u (v ≫ s) κ).symm
    _ = (z ≫ m) ≫ κ := congrArg (· ≫ κ) h
    _ = z ≫ (m ≫ κ) := Category.assoc z m κ
    _ = z ≫ 𝟙 (Q.obj K) := congrArg (z ≫ ·) h'
    _ = z := Category.comp_id z

/-- The comparison on the constant complex preserves the square of a homeomorphism. -/
theorem derivedRationalPushforwardConstantIso_square {X : TopCat.{0}} (e : X ≅ X)
    (he : e.hom ≫ e.hom = 𝟙 X) :
    let a := (derivedRationalPushforwardConstantIso e).hom
    (derivedRationalPushforward e.hom).map a ≫ a =
      (derivedRationalPushforwardSelfCompIdIso e he).hom.app (constantRationalComplex X) := by
  let F := rationalSheafPushforward e.hom
  let R := F.rightDerivedFunctorPlus
  let Q := DerivedCategory.Plus.Q (C := RationalSheaves X)
  let τ : R ⋙ R ≅ 𝟭 _ := derivedRationalPushforwardSelfCompIdIso e he
  let A := constantRationalSheaf X
  let K := boundedSingle A 0
  let a : R.obj (Q.obj K) ⟶ Q.obj K := (derivedRationalPushforwardConstantIso e).hom
  let s := rationalSheafPushforwardConstantIso e
  let b : F.mapCochainComplexPlus.obj K ⟶ K := (boundedSingleTransport F s 0).hom
  let β := rationalSheafPushforwardSelfCompCochainIso e he
  let u := F.rightDerivedFunctorPlusUnit
  let u₀ : Q.obj (F.mapCochainComplexPlus.obj K) ⟶ R.obj (Q.obj K) := u.app K
  let u₁ : Q.obj (F.mapCochainComplexPlus.obj (F.mapCochainComplexPlus.obj K)) ⟶
      R.obj (Q.obj (F.mapCochainComplexPlus.obj K)) := u.app (F.mapCochainComplexPlus.obj K)
  have : IsIso u₀ := isIso_rightDerivedUnit_of_exact F K
  have : IsIso u₁ := isIso_rightDerivedUnit_of_exact F _
  have ha : u₀ ≫ a = Q.map b := rightDerivedSingleTransport_normalized F s 0
  have hb : F.mapCochainComplexPlus.map b ≫ b = β.hom.app K :=
    boundedSingleTransport_square F A s (rationalSheafPushforwardSelfCompIdIso e he)
      (rationalSheafPushforwardConstantIso_square e he) 0
  have hn : Q.map (F.mapCochainComplexPlus.map b) ≫ u₀ = u₁ ≫ R.map (Q.map b) :=
    u.naturality b
  have ht : u₁ ≫ R.map u₀ ≫ τ.hom.app (Q.obj K) = Q.map (β.hom.app K) :=
    derivedRationalPushforwardSelfCompIdIso_normalized e he K
  change R.map a ≫ a = τ.hom.app (Q.obj K)
  rw [← cancel_epi (u₁ ≫ R.map u₀)]
  calc
    _ = u₁ ≫ R.map (u₀ ≫ a) ≫ a := by rw [R.map_comp]; simp only [Category.assoc]
    _ = u₁ ≫ R.map (Q.map b) ≫ a := congrArg (fun f => u₁ ≫ R.map f ≫ a) ha
    _ = (Q.map (F.mapCochainComplexPlus.map b) ≫ u₀) ≫ a := by rw [hn, Category.assoc]
    _ = Q.map (F.mapCochainComplexPlus.map b) ≫ Q.map b := by rw [Category.assoc, ha]
    _ = Q.map (β.hom.app K) := by rw [← Q.map_comp, hb]
    _ = _ := by rw [← ht, Category.assoc]

private theorem rationalGlobalSections_pushforwardIso_hom_app_of_eq_id {X : TopCat.{0}} (f : X ⟶ X)
    (h : f = 𝟙 X) (A : RationalSheaves X) :
    (rationalGlobalSections_pushforwardIso f).hom.app A =
      (rationalGlobalSections X).map ((eqToIso (congrArg rationalSheafPushforward h)).hom.app A) := by
  subst f
  let a := (rationalGlobalSections_topIso X).app A
  change a.hom ≫ 𝟙 _ ≫ a.inv = (rationalGlobalSections X).map (𝟙 A)
  calc
    _ = a.hom ≫ a.inv := congrArg (a.hom ≫ ·) (Category.id_comp _)
    _ = 𝟙 _ := a.hom_inv_id
    _ = _ := ((rationalGlobalSections X).map_id A).symm

private theorem rationalGlobalSections_pushforwardIso_square {X : TopCat.{0}} (e : X ≅ X)
    (he : e.hom ≫ e.hom = 𝟙 X) (A : RationalSheaves X) :
    (rationalGlobalSections_pushforwardIso e.hom).hom.app ((rationalSheafPushforward e.hom).obj A) ≫
        (rationalGlobalSections_pushforwardIso e.hom).hom.app A =
      (rationalGlobalSections X).map ((rationalSheafPushforwardSelfCompIdIso e he).hom.app A) := by
  let Γ := rationalGlobalSections X
  let a := (rationalSheafPushforwardCompIso e.hom e.hom).hom.app A
  let b := (eqToIso (congrArg rationalSheafPushforward he)).hom.app A
  have hab : (rationalGlobalSections_pushforwardIso (e.hom ≫ e.hom)).hom.app A = Γ.map b :=
    rationalGlobalSections_pushforwardIso_hom_app_of_eq_id (e.hom ≫ e.hom) he A
  exact (rationalGlobalSections_pushforwardIso_hom_app_comp e.hom e.hom A).trans
    ((congrArg (Γ.map a ≫ ·) hab).trans (Γ.map_comp a b).symm)

/-- The derived comparison for global sections preserves the square of a homeomorphism. -/
theorem derivedRationalGlobalSectionsPushforwardIso_square {X : TopCat.{0}} (e : X ≅ X)
    (he : e.hom ≫ e.hom = 𝟙 X) (P : DerivedCategory.Plus (RationalSheaves X)) :
    let ρ := (derivedRationalGlobalSectionsPushforwardIso e).hom
    ρ.app ((derivedRationalPushforward e.hom).obj P) ≫ ρ.app P =
      (derivedRationalGlobalSections X).map ((derivedRationalPushforwardSelfCompIdIso e he).hom.app P) := by
  let C := RationalSheaves X
  let D := ModuleCat.{0} ℚ
  let F := rationalSheafPushforward e.hom
  let G := rationalGlobalSections X
  let θ := derivedRationalGlobalSectionsPushforwardIso e
  let τ := derivedRationalPushforwardSelfCompIdIso e he
  let α := mapCochainComplexPlusCompNatIso F G (rationalGlobalSections_pushforwardIso e.hom)
  let β := rationalSheafPushforwardSelfCompCochainIso e he
  have hθ (K : CochainComplex.Plus C) :
      G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
        G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) ≫
        θ.hom.app ((DerivedCategory.Plus.Q (C := C)).obj K) =
      (DerivedCategory.Plus.Q (C := D)).map (α.hom.app K) ≫ G.rightDerivedFunctorPlusUnit.app K :=
    rightDerivedCompNatIso_normalized F G (rationalGlobalSections_pushforwardIso e.hom) (fun L => by
      have (i : ℤ) : Injective ((F.mapCochainComplexPlus.obj
          ((InjectiveObject.ι C).mapCochainComplexPlus.obj L)).obj.X i) := by
        change Injective (F.obj (L.obj.X i).obj)
        infer_instance
      exact isIso_rightDerivedUnit_of_injective G _) K
  have hτ (K : CochainComplex.Plus C) :
      F.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj K) ≫
        F.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app K) ≫
        τ.hom.app ((DerivedCategory.Plus.Q (C := C)).obj K) =
      (DerivedCategory.Plus.Q (C := C)).map (β.hom.app K) :=
    derivedRationalPushforwardSelfCompIdIso_normalized e he K
  have hαβ (K : CochainComplex.Plus C) : α.hom.app (F.mapCochainComplexPlus.obj K) ≫ α.hom.app K =
      G.mapCochainComplexPlus.map (β.hom.app K) := by
    apply (CochainComplex.Plus.ι D).map_injective
    apply HomologicalComplex.Hom.ext
    funext i
    change ((α.hom.app (F.mapCochainComplexPlus.obj K)).hom.f i ≫ (α.hom.app K).hom.f i) =
      G.map ((β.hom.app K).hom.f i)
    have hβ : (β.hom.app K).hom.f i =
        (rationalSheafPushforwardSelfCompIdIso e he).hom.app (K.obj.X i) :=
      rationalSheafPushforwardSelfCompCochainIso_hom_f e he K i
    rw [mapCochainComplexPlusCompNatIso_hom_f, mapCochainComplexPlusCompNatIso_hom_f, hβ]
    exact rationalGlobalSections_pushforwardIso_square e he (K.obj.X i)
  let Q := DerivedCategory.Plus.Q (C := C)
  let I := (InjectiveObject.ι C).mapCochainComplexPlus
  have : (I ⋙ Q).EssSurj := (CochainComplex.Plus.localizerMorphism C).essSurj_of_hasRightResolutions Q
  let K := (I ⋙ Q).objPreimage P
  let ε := (I ⋙ Q).objObjPreimageIso P
  let R := F.rightDerivedFunctorPlus
  let S := G.rightDerivedFunctorPlus
  let lhs : (R ⋙ R) ⋙ S ⟶ S :=
    (Functor.associator R R S).hom ≫ Functor.whiskerLeft R θ.hom ≫ θ.hom
  let rhs : (R ⋙ R) ⋙ S ⟶ S := Functor.whiskerRight τ.hom S ≫ (Functor.leftUnitor S).hom
  have hl (T : DerivedCategory.Plus C) : lhs.app T = θ.hom.app (R.obj T) ≫ θ.hom.app T := by
    change 𝟙 _ ≫ (θ.hom.app (R.obj T) ≫ θ.hom.app T) = _
    exact Category.id_comp _
  have hr (T : DerivedCategory.Plus C) : rhs.app T = S.map (τ.hom.app T) := by
    change S.map (τ.hom.app T) ≫ 𝟙 _ = _
    exact Category.comp_id _
  have hK : lhs.app ((I ⋙ Q).obj K) = rhs.app ((I ⋙ Q).obj K) := by
    have (i : ℤ) : Injective ((I.obj K).obj.X i) := (K.obj.X i).2
    rw [hl, hr]
    exact derivedComparisonSquareAtInjectives F G θ τ α β hθ hτ hαβ (I.obj K)
  have hP : lhs.app P = rhs.app P := by
    rw [← cancel_epi (((R ⋙ R) ⋙ S).map ε.hom), lhs.naturality, rhs.naturality, hK]
  exact (hl P).symm.trans (hP.trans (hr P))

private def rationalSheafPushforwardRectangleIso {U X : TopCat.{0}} (j : U ⟶ X)
    (u : U ≅ U) (e : X ≅ X) (comm : j ≫ e.hom = u.hom ≫ j) :
    rationalSheafPushforward j ⋙ rationalSheafPushforward e.hom ≅
      rationalSheafPushforward u.hom ⋙ rationalSheafPushforward j :=
  rationalSheafPushforwardCompIso j e.hom ≪≫ eqToIso (congrArg rationalSheafPushforward comm) ≪≫
    (rationalSheafPushforwardCompIso u.hom j).symm

set_option maxHeartbeats 500000 in
private theorem rationalSheafPushforwardRectangleIso_square {U X : TopCat.{0}} (j : U ⟶ X)
    (u : U ≅ U) (e : X ≅ X) (comm : j ≫ e.hom = u.hom ≫ j)
    (hu : u.hom ≫ u.hom = 𝟙 U) (he : e.hom ≫ e.hom = 𝟙 X) (A : RationalSheaves U) :
    let P := rationalSheafPushforward j
    let F := rationalSheafPushforward u.hom
    let G := rationalSheafPushforward e.hom
    let r := (rationalSheafPushforwardRectangleIso j u e comm).hom
    G.map (r.app A) ≫ r.app (F.obj A) ≫
      P.map ((rationalSheafPushforwardSelfCompIdIso u hu).hom.app A) =
    (rationalSheafPushforwardSelfCompIdIso e he).hom.app (P.obj A) := by
  let P := rationalSheafPushforward j
  let F := rationalSheafPushforward u.hom
  let G := rationalSheafPushforward e.hom
  let r := (rationalSheafPushforwardRectangleIso j u e comm).hom
  let a (B : RationalSheaves U) := (eqToHom (congrArg rationalSheafPushforward comm)).app B
  let b := (eqToHom (congrArg rationalSheafPushforward hu)).app A
  let c := (eqToHom (congrArg rationalSheafPushforward he)).app (P.obj A)
  have ha (B : RationalSheaves U) : r.app B = a B := by
    change 𝟙 _ ≫ a B ≫ 𝟙 _ = a B
    exact (Category.id_comp _).trans (Category.comp_id _)
  have hb : (rationalSheafPushforwardSelfCompIdIso u hu).hom.app A = b := by
    change 𝟙 _ ≫ b = b
    exact Category.id_comp _
  have hc : (rationalSheafPushforwardSelfCompIdIso e he).hom.app (P.obj A) = c := by
    change 𝟙 _ ≫ c = c
    exact Category.id_comp _
  change G.map (r.app A) ≫ r.app (F.obj A) ≫
    P.map ((rationalSheafPushforwardSelfCompIdIso u hu).hom.app A) =
      (rationalSheafPushforwardSelfCompIdIso e he).hom.app (P.obj A)
  rw [ha, ha, hb, hc]
  let pa (B : RationalSheaves U) := Functor.congr_obj (congrArg rationalSheafPushforward comm) B
  let pb := Functor.congr_obj (congrArg rationalSheafPushforward hu) A
  let pc := Functor.congr_obj (congrArg rationalSheafPushforward he) (P.obj A)
  have ha' (B : RationalSheaves U) : a B = eqToHom (pa B) := eqToHom_app _ _
  have hb' : b = eqToHom pb := eqToHom_app _ _
  have hc' : c = eqToHom pc := eqToHom_app _ _
  have hmG : G.map (eqToHom (pa A)) = eqToHom (congrArg G.obj (pa A)) := eqToHom_map _ _
  have hmP : P.map (eqToHom pb) = eqToHom (congrArg P.obj pb) := eqToHom_map _ _
  rw [ha', ha', hb', hc']
  change G.map (eqToHom (pa A)) ≫ eqToHom (pa (F.obj A)) ≫ P.map (eqToHom pb) = eqToHom pc
  refine (congrArg (fun f => f ≫ eqToHom (pa (F.obj A)) ≫ P.map (eqToHom pb)) hmG).trans ?_
  refine (congrArg (fun f => eqToHom (congrArg G.obj (pa A)) ≫ eqToHom (pa (F.obj A)) ≫ f) hmP).trans ?_
  exact (congrArg (eqToHom (congrArg G.obj (pa A)) ≫ ·)
    (eqToHom_trans (pa (F.obj A)) (congrArg P.obj pb))).trans
    (eqToHom_trans (congrArg G.obj (pa A)) ((pa (F.obj A)).trans (congrArg P.obj pb)))

/-- The comparison of the two derived direct-image composites respects the two involutions. -/
theorem derivedRationalPushforwardSquareIso_square {U X : TopCat.{0}} (j : U ⟶ X)
    (u : U ≅ U) (e : X ≅ X) (comm : j ≫ e.hom = u.hom ≫ j)
    (hu : u.hom ≫ u.hom = 𝟙 U) (he : e.hom ≫ e.hom = 𝟙 X)
    (T : DerivedCategory.Plus (RationalSheaves U)) :
    let J := derivedRationalPushforward j
    let F := derivedRationalPushforward u.hom
    let G := derivedRationalPushforward e.hom
    let r := (derivedRationalPushforwardSquareIso j j u e comm).hom
    G.map (r.app T) ≫ r.app (F.obj T) ≫
      J.map ((derivedRationalPushforwardSelfCompIdIso u hu).hom.app T) =
    (derivedRationalPushforwardSelfCompIdIso e he).hom.app (J.obj T) := by
  let C := RationalSheaves U
  let D := RationalSheaves X
  let F := rationalSheafPushforward u.hom
  let G := rationalSheafPushforward e.hom
  let J := rationalSheafPushforward j
  let η := rationalSheafPushforwardRectangleIso j u e comm
  let RF := F.rightDerivedFunctorPlus
  let RG := G.rightDerivedFunctorPlus
  let RJ := J.rightDerivedFunctorPlus
  let r := derivedRationalPushforwardSquareIso j j u e comm
  let τ := derivedRationalPushforwardSelfCompIdIso u hu
  let σ := derivedRationalPushforwardSelfCompIdIso e he
  let α : J.mapCochainComplexPlus ⋙ G.mapCochainComplexPlus ≅
      F.mapCochainComplexPlus ⋙ J.mapCochainComplexPlus := mapCochainComplexPlusCompNatIso J G η
  let β := rationalSheafPushforwardSelfCompCochainIso u hu
  let γ := rationalSheafPushforwardSelfCompCochainIso e he
  let Q := DerivedCategory.Plus.Q (C := C)
  let I := (InjectiveObject.ι C).mapCochainComplexPlus
  have : (I ⋙ Q).EssSurj := (CochainComplex.Plus.localizerMorphism C).essSurj_of_hasRightResolutions Q
  let K₀ := (I ⋙ Q).objPreimage T
  let ε := (I ⋙ Q).objObjPreimageIso T
  let K := I.obj K₀
  have (i : ℤ) : Injective (K.obj.X i) := (K₀.obj.X i).2
  have hα : G.mapCochainComplexPlus.map (α.hom.app K) ≫
      α.hom.app (F.mapCochainComplexPlus.obj K) ≫ J.mapCochainComplexPlus.map (β.hom.app K) =
      γ.hom.app (J.mapCochainComplexPlus.obj K) := by
    apply (CochainComplex.Plus.ι D).map_injective
    apply HomologicalComplex.Hom.ext
    funext i
    change G.map ((α.hom.app K).hom.f i) ≫
      (α.hom.app (F.mapCochainComplexPlus.obj K)).hom.f i ≫ J.map ((β.hom.app K).hom.f i) =
      (γ.hom.app (J.mapCochainComplexPlus.obj K)).hom.f i
    simp only [α, β, γ, rationalSheafPushforwardSelfCompCochainIso, mapCochainComplexPlusCompNatIso_hom_f]
    exact rationalSheafPushforwardRectangleIso_square j u e comm hu he (K.obj.X i)
  have hK := derivedRectangleSquareAtInjective F G J r τ σ α β γ K
    (derivedRectangleNormalization F G J η)
    (derivedRationalPushforwardSelfCompIdIso_normalized u hu K)
    (derivedRationalPushforwardSelfCompIdIso_normalized e he (J.mapCochainComplexPlus.obj K)) hα
  let lhs : (RJ ⋙ RG) ⋙ RG ⟶ RJ :=
    Functor.whiskerRight r.hom RG ≫ (Functor.associator RF RJ RG).hom ≫
      Functor.whiskerLeft RF r.hom ≫ (Functor.associator RF RF RJ).inv ≫
      Functor.whiskerRight τ.hom RJ ≫ (Functor.leftUnitor RJ).hom
  let rhs : (RJ ⋙ RG) ⋙ RG ⟶ RJ :=
    (Functor.associator RJ RG RG).hom ≫ Functor.whiskerLeft RJ σ.hom ≫ (Functor.rightUnitor RJ).hom
  have hL (P : DerivedCategory.Plus C) : lhs.app P =
      RG.map (r.hom.app P) ≫ r.hom.app (RF.obj P) ≫ RJ.map (τ.hom.app P) := by
    change RG.map (r.hom.app P) ≫ 𝟙 _ ≫ r.hom.app (RF.obj P) ≫ 𝟙 _ ≫
      RJ.map (τ.hom.app P) ≫ 𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id]
  have hR (P : DerivedCategory.Plus C) : rhs.app P = σ.hom.app (RJ.obj P) := by
    change 𝟙 _ ≫ σ.hom.app (RJ.obj P) ≫ 𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id]
  have hT : lhs.app T = rhs.app T := by
    rw [← cancel_epi (((RJ ⋙ RG) ⋙ RG).map ε.hom), lhs.naturality, rhs.naturality]
    change lhs.app (Q.obj K) ≫ RJ.map ε.hom = rhs.app (Q.obj K) ≫ RJ.map ε.hom
    rw [hL, hR, hK]
  exact (hL T).symm.trans (hT.trans (hR T))

abbrev untruncatedDeligneComplex {U X : TopCat.{0}} (j : U ⟶ X) :=
  (derivedRationalPushforward j).obj (constantRationalComplex U)

/-- Transport of the derived direct image before the Deligne truncation. -/
def untruncatedDeligneComplexHomeomorphismIso {U X V Y : TopCat.{0}}
    (j : U ⟶ X) (k : V ⟶ Y) (u : U ≅ V) (e : X ≅ Y)
    (comm : j ≫ e.hom = u.hom ≫ k) :
    (derivedRationalPushforward e.hom).obj (untruncatedDeligneComplex j) ≅
      untruncatedDeligneComplex k :=
  (derivedRationalPushforwardSquareIso j k u e comm).app (constantRationalComplex U) ≪≫
    (derivedRationalPushforward k).mapIso (derivedRationalPushforwardConstantIso u)

/-- The transport of the untruncated direct image preserves the square of the involution. -/
theorem untruncatedDeligneComplexHomeomorphismIso_square {U X : TopCat.{0}}
    (j : U ⟶ X) (u : U ≅ U) (e : X ≅ X) (comm : j ≫ e.hom = u.hom ≫ j)
    (hu : u.hom ≫ u.hom = 𝟙 U) (he : e.hom ≫ e.hom = 𝟙 X) :
    let a := (untruncatedDeligneComplexHomeomorphismIso j j u e comm).hom
    (derivedRationalPushforward e.hom).map a ≫ a =
      (derivedRationalPushforwardSelfCompIdIso e he).hom.app (untruncatedDeligneComplex j) := by
  let P := constantRationalComplex U
  let F := derivedRationalPushforward u.hom
  let G := derivedRationalPushforward e.hom
  let J := derivedRationalPushforward j
  let r : J ⋙ G ⟶ F ⋙ J := (derivedRationalPushforwardSquareIso j j u e comm).hom
  let c : F.obj P ⟶ P := (derivedRationalPushforwardConstantIso u).hom
  let a : G.obj (J.obj P) ⟶ J.obj P := (untruncatedDeligneComplexHomeomorphismIso j j u e comm).hom
  let t := (derivedRationalPushforwardSelfCompIdIso u hu).hom.app P
  let s := (derivedRationalPushforwardSelfCompIdIso e he).hom.app (J.obj P)
  have hnat : G.map (J.map c) ≫ r.app P = r.app (F.obj P) ≫ J.map (F.map c) := r.naturality c
  have hc : F.map c ≫ c = t := derivedRationalPushforwardConstantIso_square u hu
  change G.map a ≫ a = s
  change G.map (r.app P ≫ J.map c) ≫ (r.app P ≫ J.map c) = s
  calc
    _ = G.map (r.app P) ≫ ((G.map (J.map c) ≫ r.app P) ≫ J.map c) := by
      rw [G.map_comp]; simp only [Category.assoc]
    _ = G.map (r.app P) ≫ ((r.app (F.obj P) ≫ J.map (F.map c)) ≫ J.map c) :=
      congrArg (fun x => G.map (r.app P) ≫ (x ≫ J.map c)) hnat
    _ = G.map (r.app P) ≫ r.app (F.obj P) ≫ J.map t := by
      simp only [Category.assoc, ← J.map_comp, hc]
    _ = s := derivedRationalPushforwardSquareIso_square j u e comm hu he P

/-- A commutative square of open embeddings and homeomorphisms transports the Deligne complex. -/
def deligneComplexHomeomorphismIso {U X V Y : TopCat.{0}}
    (j : U ⟶ X) (k : V ⟶ Y) (hj : Topology.IsOpenEmbedding j) (hk : Topology.IsOpenEmbedding k)
    (u : U ≅ V) (e : X ≅ Y) (comm : j ≫ e.hom = u.hom ≫ k) (d : ℕ) :
    (derivedRationalPushforward e.hom).obj (deligneComplex j hj d) ≅ deligneComplex k hk d := by
  let T := (DerivedCategory.Plus.TStructure.t (C := RationalSheaves Y)).truncLE ((d : ℤ) - 1)
  exact derivedRationalPushforwardTruncLEIso e (untruncatedDeligneComplex j) ((d : ℤ) - 1) ≪≫
    T.mapIso (untruncatedDeligneComplexHomeomorphismIso j k u e comm)

/-- The induced isomorphism of rational intersection cohomology groups of the two pairs. -/
def rationalIntersectionCohomologyHomeomorphismIso {U X V Y : TopCat.{0}}
    (j : U ⟶ X) (k : V ⟶ Y) (hj : Topology.IsOpenEmbedding j) (hk : Topology.IsOpenEmbedding k)
    (u : U ≅ V) (e : X ≅ Y) (comm : j ≫ e.hom = u.hom ≫ k) (d : ℕ) (n : ℤ) :
    rationalIntersectionCohomology j hj d n ≅ rationalIntersectionCohomology k hk d n :=
  (DerivedCategory.Plus.homologyFunctor _ n).mapIso
    (((derivedRationalGlobalSectionsPushforwardIso e).app (deligneComplex j hj d)).symm ≪≫
      (derivedRationalGlobalSections Y).mapIso (deligneComplexHomeomorphismIso j k hj hk u e comm d))

def rationalIntersectionCohomologyHomeomorphism {U X V Y : TopCat.{0}}
    (j : U ⟶ X) (k : V ⟶ Y) (hj : Topology.IsOpenEmbedding j) (hk : Topology.IsOpenEmbedding k)
    (u : U ≅ V) (e : X ≅ Y) (comm : j ≫ e.hom = u.hom ≫ k) (d : ℕ) (n : ℤ) :
    rationalIntersectionCohomology j hj d n ≃ₗ[ℚ] rationalIntersectionCohomology k hk d n :=
  (rationalIntersectionCohomologyHomeomorphismIso j k hj hk u e comm d n).toLinearEquiv

/-- Topological involutions of the pair act as involutions on rational intersection cohomology. -/
theorem rationalIntersectionCohomologyHomeomorphismIso_square {U X : TopCat.{0}}
    (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j) (u : U ≅ U) (e : X ≅ X)
    (comm : j ≫ e.hom = u.hom ≫ j) (hu : u.hom ≫ u.hom = 𝟙 U)
    (he : e.hom ≫ e.hom = 𝟙 X) (d : ℕ) (n : ℤ) :
    let s := (rationalIntersectionCohomologyHomeomorphismIso j j hj hj u e comm d n).hom
    s ≫ s = 𝟙 (rationalIntersectionCohomology j hj d n) := by
  let F := derivedRationalPushforward e.hom
  let Γ := derivedRationalGlobalSections X
  let t := DerivedCategory.Plus.TStructure.t (C := RationalSheaves X)
  let m := (d : ℤ) - 1
  let A := untruncatedDeligneComplex j
  let B := (t.truncLE m).obj A
  let τ := derivedRationalPushforwardSelfCompIdIso e he
  let α := derivedRationalPushforwardTruncLENatIso e m
  let a := (untruncatedDeligneComplexHomeomorphismIso j j u e comm).hom
  let b : F.obj B ⟶ B := (deligneComplexHomeomorphismIso j j hj hj u e comm d).hom
  have hBefore : F.map a ≫ a = τ.hom.app A :=
    untruncatedDeligneComplexHomeomorphismIso_square j u e comm hu he
  have hB : F.map b ≫ b = τ.hom.app B := by
    change F.map (α.hom.app A ≫ (t.truncLE m).map a) ≫
      α.hom.app A ≫ (t.truncLE m).map a = τ.hom.app B
    have hNat : F.map ((t.truncLE m).map a) ≫ α.hom.app A =
        α.hom.app (F.obj A) ≫ (t.truncLE m).map (F.map a) := α.hom.naturality a
    rw [F.map_comp, Category.assoc, ← Category.assoc _ (α.hom.app A), hNat]
    simp only [Category.assoc, ← Functor.map_comp, hBefore]
    exact derivedRationalPushforwardTruncLEIso_square e τ A m
  let ρ : F ⋙ Γ ≅ Γ := derivedRationalGlobalSectionsPushforwardIso e
  have hSections : ρ.hom.app (F.obj B) ≫ ρ.hom.app B = Γ.map (τ.hom.app B) :=
    derivedRationalGlobalSectionsPushforwardIso_square e he B
  let φ : Γ.obj B ⟶ Γ.obj B := ρ.inv.app B ≫ Γ.map b
  have hφ : φ ≫ φ = 𝟙 (Γ.obj B) := by
    have hr : Γ.map b ≫ ρ.inv.app B = ρ.inv.app (F.obj B) ≫ Γ.map (F.map b) :=
      ρ.inv.naturality b
    calc
      φ ≫ φ = ρ.inv.app B ≫ (Γ.map b ≫ ρ.inv.app B) ≫ Γ.map b := by
        simp only [φ, Category.assoc]
      _ = ρ.inv.app B ≫ ρ.inv.app (F.obj B) ≫ (Γ.map (F.map b) ≫ Γ.map b) := by
        rw [hr]
        simp only [Category.assoc]
      _ = 𝟙 (Γ.obj B) := by
        rw [← Γ.map_comp, hB, ← hSections]
        simp only [Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
  let H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{0} ℚ) n
  change H.map φ ≫ H.map φ = 𝟙 _
  rw [← H.map_comp, hφ, H.map_id]

/-- An involutive pair comparison acts involutively on the rational vector space. -/
theorem rationalIntersectionCohomologyHomeomorphism_involutive {U X : TopCat.{0}}
    (j : U ⟶ X) (hj : Topology.IsOpenEmbedding j) (u : U ≅ U) (e : X ≅ X)
    (comm : j ≫ e.hom = u.hom ≫ j) (hu : u.hom ≫ u.hom = 𝟙 U)
    (he : e.hom ≫ e.hom = 𝟙 X) (d : ℕ) (n : ℤ) :
    Function.Involutive (rationalIntersectionCohomologyHomeomorphism j j hj hj u e comm d n) := by
  intro x
  exact congrArg (fun (f : rationalIntersectionCohomology j hj d n ⟶ _) => f x)
    (rationalIntersectionCohomologyHomeomorphismIso_square j hj u e comm hu he d n)

end

end Mumford.DeligneIntersectionComplex
