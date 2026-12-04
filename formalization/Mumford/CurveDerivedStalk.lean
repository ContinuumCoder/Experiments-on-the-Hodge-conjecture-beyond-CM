import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Topology.Sheaves.Abelian
import Mumford.CurveDerivedPushforward

/-!
# Stalks of the rational derived direct image

A bounded-below injective model of the constant sheaf computes derived
pushforward. Its section cohomology presheaf has the same stalk as the
actual higher direct-image sheaf. This expresses the native stalk in
terms of an explicit local cohomology model.
-/

namespace Mumford.CurveDerivedStalk

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor TopologicalSpace TopCat.Presheaf Opposite
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private abbrev Coeff := ModuleCat.{0} ℚ

local instance rationalHasSheafify (X : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology X) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _

local instance : HasDerivedCategory Coeff := HasDerivedCategory.standard _

local instance rationalGlobalSectionsRightAdjoint (X : TopCat.{0}) :
    (rationalGlobalSections X).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Coeff).isRightAdjoint

local instance rationalGlobalSectionsAdditive (X : TopCat.{0}) :
    (rationalGlobalSections X).Additive := Functor.additive_of_preserves_binary_products _

local instance rationalSheafPushforwardAdditive {X S : TopCat.{0}} (f : X ⟶ S) :
    (rationalSheafPushforward f).Additive where
  map_add := by
    intro A B g h
    apply Sheaf.hom_ext
    apply NatTrans.ext
    rfl

local instance rationalPresheafStalkPreservesFiniteLimits {S : TopCat.{0}} (s : S) :
    PreservesFiniteLimits (stalkFunctor Coeff s) := by
  let F : ((Opens S)ᵒᵖ ⥤ Coeff) ⥤ ((OpenNhds s)ᵒᵖ ⥤ Coeff) :=
    (Functor.whiskeringLeft _ _ _).obj (OpenNhds.inclusion s).op
  exact comp_preservesFiniteLimits F (colim : ((OpenNhds s)ᵒᵖ ⥤ Coeff) ⥤ _)

/-- An actual bounded-below injective model of the constant rational sheaf. -/
structure ConstantInjectiveModel (X : TopCat.{0}) where
  terms : CochainComplex.Plus (InjectiveObject (RationalSheaves X))
  resolve : DerivedCategory.Plus.Q.obj ((InjectiveObject.ι (RationalSheaves X)).mapCochainComplexPlus.obj terms) ≅
    constantRationalComplex X

/-- The constant sheaf always has the bounded-below injective model used here. -/
def constantInjectiveModel (X : TopCat.{0}) : ConstantInjectiveModel X :=
  Classical.choice (by
    have : (constantRationalComplex X).IsGE 0 := inferInstanceAs
      (((DerivedCategory.Plus.singleFunctor _ 0).obj (constantRationalSheaf X)).IsGE 0)
    obtain ⟨I, _, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso (constantRationalComplex X) 0
    exact ⟨⟨I, e⟩⟩)

/-- Extend an ordinary injective resolution to integer degrees to obtain
the actual bounded-below derived-category model. -/
def ofInjectiveResolution (X : TopCat.{0}) (I : InjectiveResolution (constantRationalSheaf X)) :
    ConstantInjectiveModel X := by
  let e := ComplexShape.embeddingUpNat
  let K := I.cocomplex.extend e
  have hK (q : ℤ) : Injective (K.X q) := by
    by_cases hq : ∃ n : ℕ, (n : ℤ) = q
    · obtain ⟨n, rfl⟩ := hq
      exact Injective.of_iso (I.cocomplex.extendXIso e (i := n) rfl).symm (I.injective n)
    · exact (I.cocomplex.isZero_extend_X e q (fun n hn => hq ⟨n, hn⟩)).injective
  let L : CochainComplex (InjectiveObject (RationalSheaves X)) ℤ :=
    HomologicalComplex.liftObjectProperty _ K hK
  have hL : L.IsStrictlyGE 0 := by
    rw [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _)]
    change CochainComplex.IsStrictlyGE K 0
    dsimp [K, e]
    infer_instance
  refine ⟨⟨L, 0, hL⟩, ?_⟩
  let α := (HomologicalComplex.extendSingleIso e (constantRationalSheaf X) 0 0 rfl).inv ≫
    HomologicalComplex.extendMap I.ι e
  have : QuasiIso (HomologicalComplex.extendMap I.ι e) :=
    (HomologicalComplex.quasiIso_extendMap_iff I.ι e).mpr I.quasiIso
  have : QuasiIso α := by dsimp only [α]; infer_instance
  let β : DerivedCategory.Q.obj K ≅ (DerivedCategory.singleFunctor (RationalSheaves X) 0).obj
      (constantRationalSheaf X) :=
    (asIso (DerivedCategory.Q.map α)).symm ≪≫
      ((DerivedCategory.singleFunctorIsoCompQ (RationalSheaves X) 0).app (constantRationalSheaf X)).symm
  exact DerivedCategory.Plus.ι.preimageIso (β ≪≫
    ((DerivedCategory.Plus.singleFunctorιIso (RationalSheaves X) 0).app (constantRationalSheaf X)).symm)

/-- Termwise direct image of the chosen bounded-below injective model. -/
abbrev pushedComplex {X S : TopCat.{0}} (f : X ⟶ S) (I : ConstantInjectiveModel X) :
    CochainComplex.Plus (RationalSheaves S) :=
  (rationalSheafPushforward f).mapCochainComplexPlus.obj
    ((InjectiveObject.ι (RationalSheaves X)).mapCochainComplexPlus.obj I.terms)

/-- The chosen termwise injective model represents the actual derived
direct image, with comparison given by the derived unit. -/
def pushedComplexIso {X S : TopCat.{0}} (f : X ⟶ S) (I : ConstantInjectiveModel X) :
    DerivedCategory.Plus.Q.obj (pushedComplex f I) ≅ directImageConstant f :=
  asIso ((rationalSheafPushforward f).rightDerivedFunctorPlusUnit.app
    ((InjectiveObject.ι (RationalSheaves X)).mapCochainComplexPlus.obj I.terms)) ≪≫
    (derivedRationalPushforward f).mapIso I.resolve

private abbrev pushedPresheafComplex {X S : TopCat.{0}} (f : X ⟶ S) (I : ConstantInjectiveModel X) :
    CochainComplex (S.Presheaf Coeff) ℤ :=
  ((TopCat.Sheaf.forget Coeff S).mapHomologicalComplex (.up ℤ)).obj (pushedComplex f I).obj

/-- The presheaf of local section cohomology from a fixed actual injective
resolution on the total space, after pushing its terms to the base. -/
abbrev directImageModelPresheaf {X S : TopCat.{0}} (f : X ⟶ S) (I : ConstantInjectiveModel X)
    (n : ℤ) : S.Presheaf Coeff := (pushedPresheafComplex f I).homology n

/-- The actual higher direct-image stalk is canonically the stalk of the
presheaf obtained by taking cohomology of the pushforward model sections. -/
def directImageStalkModelIso {X S : TopCat.{0}} (f : X ⟶ S) (I : ConstantInjectiveModel X) (n : ℤ) (s : S) :
    (stalkFunctor Coeff s).obj (((DerivedCategory.Plus.homologyFunctor (RationalSheaves S) n).obj
      (directImageConstant f)).1) ≅
      (directImageModelPresheaf f I n).stalk s := by
  let K := (pushedComplex f I).obj
  let F := TopCat.Sheaf.forget Coeff S
  let T := stalkFunctor Coeff s
  let H := DerivedCategory.Plus.homologyFunctor (RationalSheaves S) n
  let e₁ : H.obj (directImageConstant f) ≅ K.homology n :=
    (H.mapIso (pushedComplexIso f I).symm) ≪≫ (DerivedCategory.homologyFunctorFactors (RationalSheaves S) n).app K
  let e₂ : ((T.mapHomologicalComplex (.up ℤ)).obj (pushedPresheafComplex f I)).homology n ≅
      (directImageModelPresheaf f I n).stalk s :=
    ((pushedPresheafComplex f I).sc n).mapHomologyIso T
  let e₃ : ((T.mapHomologicalComplex (.up ℤ)).obj (pushedPresheafComplex f I)).homology n ≅
      (F ⋙ T).obj (K.homology n) := (K.sc n).mapHomologyIso (F ⋙ T)
  exact (F ⋙ T).mapIso e₁ ≪≫ e₃.symm ≪≫ e₂

/-- The native higher direct image is the sheafification of the section
cohomology presheaf of its ambient injective model. -/
def directImageSheafModelIso {X S : TopCat.{0}} (f : X ⟶ S) (I : ConstantInjectiveModel X) (n : ℤ) :
    (DerivedCategory.Plus.homologyFunctor (RationalSheaves S) n).obj (directImageConstant f) ≅
      (presheafToSheaf (Opens.grothendieckTopology S) Coeff).obj (directImageModelPresheaf f I n) := by
  let K := (pushedComplex f I).obj
  let F := TopCat.Sheaf.forget Coeff S
  let G := presheafToSheaf (Opens.grothendieckTopology S) Coeff
  letI : G.Additive := Functor.additive_of_preserves_binary_products G
  letI : PreservesFiniteLimits G := inferInstanceAs (PreservesFiniteLimits (presheafToSheaf (Opens.grothendieckTopology S) Coeff))
  letI : PreservesFiniteColimits G := inferInstanceAs (PreservesFiniteColimits (presheafToSheaf (Opens.grothendieckTopology S) Coeff))
  let H := DerivedCategory.Plus.homologyFunctor (RationalSheaves S) n
  let e₁ : H.obj (directImageConstant f) ≅ K.homology n :=
    (H.mapIso (pushedComplexIso f I).symm) ≪≫ (DerivedCategory.homologyFunctorFactors (RationalSheaves S) n).app K
  let e : F ⋙ G ≅ 𝟭 _ := asIso (sheafificationAdjunction (Opens.grothendieckTopology S) Coeff).counit
  let eK : (G.mapHomologicalComplex (.up ℤ)).obj (pushedPresheafComplex f I) ≅ K :=
    (NatIso.mapHomologicalComplex e (.up ℤ)).app K ≪≫ (Functor.mapHomologicalComplexIdIso _ _).app K
  let e₂ := HomologicalComplex.homologyMapIso eK n
  let e₃ := ((pushedPresheafComplex f I).sc n).mapHomologyIso G
  exact e₁ ≪≫ e₂.symm ≪≫ e₃

private abbrev sectionFunctor {S : TopCat.{0}} (U : Opens S) : S.Presheaf Coeff ⥤ Coeff :=
  (evaluation (Opens S)ᵒᵖ Coeff).obj (op U)

local instance {S : TopCat.{0}} (U : Opens S) : (sectionFunctor U).Additive where

local instance {S : TopCat.{0}} (U : Opens S) : PreservesFiniteLimits (sectionFunctor U) :=
  inferInstanceAs (PreservesFiniteLimits ((evaluation (Opens S)ᵒᵖ Coeff).obj (op U)))

local instance {S : TopCat.{0}} (U : Opens S) : PreservesFiniteColimits (sectionFunctor U) :=
  inferInstanceAs (PreservesFiniteColimits ((evaluation (Opens S)ᵒᵖ Coeff).obj (op U)))

/-- The genuine complex of sections over `f⁻¹(U)` of the original
injective model. Pushforward evaluates these very same sections. -/
abbrev preimageSectionComplex {X S : TopCat.{0}} (f : X ⟶ S) (I : ConstantInjectiveModel X)
    (U : Opens S) : CochainComplex Coeff ℤ :=
  ((sectionFunctor U).mapHomologicalComplex (.up ℤ)).obj (pushedPresheafComplex f I)

/-- The direct-image model presheaf has the advertised local section
cohomology groups, using the exact evaluation functor. -/
def sectionModelCohomologyIso {X S : TopCat.{0}} (f : X ⟶ S) (I : ConstantInjectiveModel X)
    (U : Opens S) (n : ℤ) : (preimageSectionComplex f I U).homology n ≅
      (directImageModelPresheaf f I n).obj (op U) :=
  ((pushedPresheafComplex f I).sc n).mapHomologyIso (sectionFunctor U)

/-- The same comparison simultaneously on all opens and their restriction maps. -/
def sectionModelCohomologyPresheafIso {X S : TopCat.{0}} (f : X ⟶ S) (I : ConstantInjectiveModel X)
    (n : ℤ) : (pushedPresheafComplex f I).asFunctor ⋙ HomologicalComplex.homologyFunctor Coeff (.up ℤ) n ≅
      directImageModelPresheaf f I n :=
  NatIso.ofComponents (fun U => sectionModelCohomologyIso f I U.unop n) (fun {U V} r => by
    let τ : sectionFunctor U.unop ⟶ sectionFunctor V.unop := (evaluation (Opens S)ᵒᵖ Coeff).map r
    change ShortComplex.homologyMap (((pushedPresheafComplex f I).sc n).mapNatTrans τ) ≫ _ = _
    rw [ShortComplex.homologyMap_mapNatTrans]
    simp only [sectionModelCohomologyIso, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl)

/-- Total-space rational cohomology is the top-open cohomology of the
same direct-image model. This is the derived sections unit calculated
on the injective model, followed by evaluation on the actual top open. -/
def totalCohomologyModelIso {X S : TopCat.{0}} (f : X ⟶ S) (I : ConstantInjectiveModel X) (n : ℤ) :
    rationalSheafCohomology X n (constantRationalSheaf X) ≅
      (directImageModelPresheaf f I n).obj (op ⊤) := by
  let J := (InjectiveObject.ι (RationalSheaves X)).mapCochainComplexPlus.obj I.terms
  let F := rationalGlobalSections X
  let K := (F.mapCochainComplexPlus.obj J).obj
  let H := DerivedCategory.Plus.homologyFunctor Coeff n
  let e := asIso (F.rightDerivedFunctorPlusUnit.app J) ≪≫ (derivedRationalGlobalSections X).mapIso I.resolve
  let e₁ : rationalSheafCohomology X n (constantRationalSheaf X) ≅ K.homology n :=
    H.mapIso e.symm ≪≫ (DerivedCategory.homologyFunctorFactors Coeff n).app K
  let G := (sheafSections (Opens.grothendieckTopology X) Coeff).obj (op ⊤)
  letI : G.Additive := ⟨by intros; rfl⟩
  let eΓ : F ≅ G := rationalGlobalSections_topIso X
  let e₂ : K ≅ preimageSectionComplex f I ⊤ :=
    (NatIso.mapHomologicalComplex eΓ (.up ℤ)).app J.obj
  exact e₁ ≪≫ HomologicalComplex.homologyMapIso e₂ n ≪≫ sectionModelCohomologyIso f I ⊤ n

#print axioms constantInjectiveModel
#print axioms ofInjectiveResolution
#print axioms directImageStalkModelIso
#print axioms directImageSheafModelIso
#print axioms sectionModelCohomologyIso
#print axioms sectionModelCohomologyPresheafIso
#print axioms totalCohomologyModelIso

end

end Mumford.CurveDerivedStalk
