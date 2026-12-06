import Mumford.CurveDerivedStalk
import MumfordUpstream.IntegerResolutionAugmentation

/-! A comparison of ordinary injective resolutions computes the same
map on derived global sections with the canonical augmentation. -/

namespace MumfordUpstream.RationalResolutionDerivedGlobal

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedStalk
open MumfordUpstream.IntegerResolutionAugmentation

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

private abbrev R := ModuleCat.{0} ℚ
private abbrev S (X : TopCat.{0}) := RationalSheaves X
private abbrev Γ := rationalGlobalSections
private abbrev ΓD := derivedRationalGlobalSections

local instance (X : TopCat.{0}) : HasDerivedCategory (S X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory R := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (Γ X).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) R).isRightAdjoint
local instance (X : TopCat.{0}) : (Γ X).Additive := Functor.additive_of_preserves_binary_products _

private abbrev e := ComplexShape.embeddingUpNat
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := S X)
private abbrev QM := DerivedCategory.Plus.Q (C := R)

variable {X : TopCat.{0}} {A B : S X}

abbrev injectiveResolutionPlus (I : InjectiveResolution A) : CochainComplex.Plus (S X) :=
  ⟨I.cocomplex.extend e, 0, inferInstance⟩

abbrev one (A : S X) : CochainComplex.Plus (S X) :=
  ⟨(CochainComplex.singleFunctor (S X) 0).obj A, 0, inferInstance⟩

abbrev intAug (I : InjectiveResolution A) : one A ⟶ injectiveResolutionPlus I := ⟨intAugmentation I⟩

private def singleIso (A : S X) : (Q X).obj (one A) ≅ (DerivedCategory.Plus.singleFunctor (S X) 0).obj A :=
  DerivedCategory.Plus.ι.preimageIso (((DerivedCategory.singleFunctorIsoCompQ (S X) 0).app A).symm ≪≫
    ((DerivedCategory.Plus.singleFunctorιIso (S X) 0).app A).symm)

theorem singleIso_hom_id (A : S X) : (singleIso A).hom = 𝟙 ((Q X).obj (one A)) := by
  let F := DerivedCategory.Plus.ι (C := S X)
  apply F.map_injective
  rw [show F.map (singleIso A).hom = 𝟙 _ ≫ 𝟙 _ from F.map_preimage _, Category.id_comp, F.map_id]

private theorem singleIso_naturality (u : A ⟶ B) :
    (Q X).map (show one A ⟶ one B from ⟨(CochainComplex.singleFunctor (S X) 0).map u⟩) ≫ (singleIso B).hom =
      (singleIso A).hom ≫ (DerivedCategory.Plus.singleFunctor (S X) 0).map u := by
  apply (DerivedCategory.Plus.ι (C := S X)).map_injective
  let a := ((DerivedCategory.singleFunctorIsoCompQ (S X) 0).app A).symm
  let b := ((DerivedCategory.singleFunctorIsoCompQ (S X) 0).app B).symm
  let c := (DerivedCategory.Plus.singleFunctorιIso (S X) 0).symm
  let F := DerivedCategory.Plus.ι (C := S X)
  have h₁ := ((DerivedCategory.singleFunctorIsoCompQ (S X) 0).inv.naturality u)
  have h₂ := c.hom.naturality u
  rw [Functor.map_comp, Functor.map_comp]
  have hA : F.map (singleIso A).hom = a.hom ≫ c.hom.app A := F.map_preimage _
  have hB : F.map (singleIso B).hom = b.hom ≫ c.hom.app B := F.map_preimage _
  rw [hA,hB]
  change DerivedCategory.Q.map ((CochainComplex.singleFunctor (S X) 0).map u) ≫
    (b.hom ≫ c.hom.app B) = (a.hom ≫ c.hom.app A) ≫ ((DerivedCategory.Plus.singleFunctor (S X) 0) ⋙ F).map u
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ c.hom.app B) h₁).trans ((Category.assoc _ _ _).trans
      ((congrArg (a.hom ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

private instance intAug_quasiIso (I : InjectiveResolution A) : QuasiIso (intAug I).hom := by
  have : QuasiIso (extendMap I.ι e) := (quasiIso_extendMap_iff I.ι e).mpr I.quasiIso
  change QuasiIso ((extendSingleIso e A 0 0 rfl).inv ≫ extendMap I.ι e)
  infer_instance

private def resolutionAugIso (I : InjectiveResolution A) :
    (Q X).obj (one A) ≅ (Q X).obj (injectiveResolutionPlus I) := by
  let u := (Q X).map (intAug I)
  have : IsIso u := by
    apply Localization.inverts (Q X) (CochainComplex.Plus.quasiIso _)
    exact intAug_quasiIso I
  exact asIso u

/-- The natural to integer extension still resolves the actual
single object in the bounded-below derived category. -/
def injectiveResolutionToSingle (I : InjectiveResolution A) :
    (Q X).obj (injectiveResolutionPlus I) ≅ (DerivedCategory.Plus.singleFunctor (S X) 0).obj A :=
  (resolutionAugIso I).symm ≪≫ singleIso A

instance injectiveResolutionAug_isIso (I : InjectiveResolution A) : IsIso ((Q X).map (intAug I)) :=
  Localization.inverts (Q X) (CochainComplex.Plus.quasiIso _) _ (intAug_quasiIso I)

theorem injectiveResolutionToSingle_augmentation (I : InjectiveResolution A) :
    (Q X).map (intAug I) ≫ (injectiveResolutionToSingle I).hom = 𝟙 _ := by
  let v := resolutionAugIso I
  change v.hom ≫ v.inv ≫ (singleIso A).hom = 𝟙 _
  rw [v.hom_inv_id_assoc, singleIso_hom_id]

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 400000 in
theorem injectiveResolutionToSingle_eq_constant (I : InjectiveResolution (constantRationalSheaf X)) :
    (injectiveResolutionToSingle I).hom = (ofInjectiveResolution X I).resolve.hom := by
  let F := DerivedCategory.Plus.ι (C := S X)
  let K := (Q X).obj (injectiveResolutionPlus I)
  let E := (Q X).obj (one (constantRationalSheaf X))
  let a : E ⟶ K := (Q X).map (intAug I)
  let b : K ≅ E := (ofInjectiveResolution X I).resolve
  let c : K ⟶ E := (injectiveResolutionToSingle I).hom
  let α : F.obj E ⟶ F.obj K := DerivedCategory.Q.map (intAugmentation I)
  have hMapAug : F.map a = α := rfl
  have hInvImage : F.map b.inv = α := by
    have hTyped : F.map b.inv = F.map (F.preimage (𝟙 (F.obj E) ≫ (𝟙 (F.obj E) ≫ α))) := rfl
    rw [hTyped, F.map_preimage, Category.id_comp, Category.id_comp]
  have hInv : b.inv = a := F.map_injective (hInvImage.trans hMapAug.symm)
  have hAug : a ≫ c = 𝟙 E := injectiveResolutionToSingle_augmentation I
  calc
    c = b.hom ≫ b.inv ≫ c := (b.hom_inv_id_assoc c).symm
    _ = b.hom ≫ a ≫ c := congrArg (fun u : E ⟶ K => b.hom ≫ u ≫ c) hInv
    _ = b.hom := (congrArg (b.hom ≫ ·) hAug).trans (Category.comp_id b.hom)

abbrev injectiveResolutionPlusMap (I : InjectiveResolution A) (J : InjectiveResolution B) (u : A ⟶ B) :
    injectiveResolutionPlus I ⟶ injectiveResolutionPlus J := ⟨extendMap (InjectiveResolution.desc u J I) e⟩

theorem injectiveResolutionToSingle_naturality (I : InjectiveResolution A) (J : InjectiveResolution B) (u : A ⟶ B) :
    (Q X).map (injectiveResolutionPlusMap I J u) ≫ (injectiveResolutionToSingle J).hom =
      (injectiveResolutionToSingle I).hom ≫ (DerivedCategory.Plus.singleFunctor (S X) 0).map u := by
  have h : intAug I ≫ injectiveResolutionPlusMap I J u =
      (show one A ⟶ one B from ⟨(CochainComplex.singleFunctor (S X) 0).map u⟩) ≫ intAug J := by
    apply (CochainComplex.Plus.ι (S X)).map_injective
    exact intAugmentation_natural I J u
  let v := resolutionAugIso I
  let w := resolutionAugIso J
  apply (cancel_epi v.hom).mp
  rw [show (injectiveResolutionToSingle J).hom = w.inv ≫ (singleIso B).hom from rfl,
    show (injectiveResolutionToSingle I).hom = v.inv ≫ (singleIso A).hom from rfl]
  simp only [Category.assoc]
  change (Q X).map (intAug I) ≫ (Q X).map (injectiveResolutionPlusMap I J u) ≫ w.inv ≫ (singleIso B).hom =
    v.hom ≫ v.inv ≫ (singleIso A).hom ≫ (DerivedCategory.Plus.singleFunctor (S X) 0).map u
  rw [← (Q X).map_comp_assoc, h, (Q X).map_comp_assoc]
  change (Q X).map _ ≫ w.hom ≫ w.inv ≫ (singleIso B).hom = _
  rw [w.hom_inv_id_assoc, v.hom_inv_id_assoc, singleIso_naturality]

private instance injectiveResolutionPlus_injective (I : InjectiveResolution A) (q : ℤ) :
    Injective ((injectiveResolutionPlus I).obj.X q) := by
  by_cases hq : ∃ n : ℕ, (n : ℤ) = q
  · obtain ⟨n,rfl⟩ := hq
    exact Injective.of_iso (I.cocomplex.extendXIso e (i := n) rfl).symm (I.injective n)
  · exact (I.cocomplex.isZero_extend_X e q (fun n hn => hq ⟨n,hn⟩)).injective

/-- The same augmentation and derived sections unit give the native
whole-space comparison for a chosen injective resolution. -/
def resolutionDerivedGlobalIso (I : InjectiveResolution A) :
    QM.obj ((Γ X).mapCochainComplexPlus.obj (injectiveResolutionPlus I)) ≅
      (ΓD X).obj ((DerivedCategory.Plus.singleFunctor (S X) 0).obj A) := by
  have : IsIso ((Γ X).rightDerivedFunctorPlusUnit.app (injectiveResolutionPlus I)) :=
    isIso_rightDerivedUnit_of_injective (Γ X) _
  exact asIso ((Γ X).rightDerivedFunctorPlusUnit.app (injectiveResolutionPlus I)) ≪≫
    (ΓD X).mapIso (injectiveResolutionToSingle I)

/-- The inverse of the integer augmentation is the resolution adapter in
the given ordinary global-sections comparison. -/
theorem resolutionDerivedGlobalIso_hom_unit (I : InjectiveResolution A) :
    (resolutionDerivedGlobalIso I).hom =
      (Γ X).rightDerivedFunctorPlusUnit.app (injectiveResolutionPlus I) ≫
        (ΓD X).map (inv ((Q X).map (intAug I))) := by
  let e := (Q X).map (intAug I)
  let t := (injectiveResolutionToSingle I).hom
  let i := resolutionAugIso I
  have h : t = i.inv :=
    (congrArg (i.inv ≫ ·) (singleIso_hom_id A)).trans (Category.comp_id i.inv)
  have he : i.inv = inv e := rfl
  change (Γ X).rightDerivedFunctorPlusUnit.app (injectiveResolutionPlus I) ≫ (ΓD X).map t =
    (Γ X).rightDerivedFunctorPlusUnit.app (injectiveResolutionPlus I) ≫ (ΓD X).map (inv e)
  exact congrArg (fun m => (Γ X).rightDerivedFunctorPlusUnit.app (injectiveResolutionPlus I) ≫
    (ΓD X).map m) (h.trans he)

#print axioms resolutionDerivedGlobalIso_hom_unit

theorem resolutionDerivedGlobalIso_naturality (I : InjectiveResolution A) (J : InjectiveResolution B) (u : A ⟶ B) :
    QM.map ((Γ X).mapCochainComplexPlus.map (injectiveResolutionPlusMap I J u)) ≫
      (resolutionDerivedGlobalIso J).hom = (resolutionDerivedGlobalIso I).hom ≫
      (ΓD X).map ((DerivedCategory.Plus.singleFunctor (S X) 0).map u) := by
  let d := injectiveResolutionPlusMap I J u
  let D := Q X
  let F := ΓD X
  have hn : QM.map ((Γ X).mapCochainComplexPlus.map d) ≫
      (Γ X).rightDerivedFunctorPlusUnit.app (injectiveResolutionPlus J) =
      (Γ X).rightDerivedFunctorPlusUnit.app (injectiveResolutionPlus I) ≫ F.map (D.map d) :=
    (Γ X).rightDerivedFunctorPlusUnit.naturality d
  change QM.map ((Γ X).mapCochainComplexPlus.map d) ≫ (Γ X).rightDerivedFunctorPlusUnit.app (injectiveResolutionPlus J) ≫
    (ΓD X).map (injectiveResolutionToSingle J).hom =
    ((Γ X).rightDerivedFunctorPlusUnit.app (injectiveResolutionPlus I) ≫
      (ΓD X).map (injectiveResolutionToSingle I).hom) ≫ _
  rw [← Category.assoc, hn]
  simp only [Category.assoc]
  rw [← (ΓD X).map_comp, injectiveResolutionToSingle_naturality, (ΓD X).map_comp]

#print axioms injectiveResolutionToSingle_eq_constant
#print axioms resolutionDerivedGlobalIso_naturality

end
end MumfordUpstream.RationalResolutionDerivedGlobal
