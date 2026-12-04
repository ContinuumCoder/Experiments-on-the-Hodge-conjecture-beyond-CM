import Mumford.CurveDerivedStalk
import MumfordUpstream.FiberBettiStalk
import MumfordUpstream.RationalOpenCochainComparison
import MumfordUpstream.PresheafExtensionSectionHomology
import MumfordUpstream.RationalResolutionDerivedGlobal
import MumfordUpstream.CurveBettiGlobalComparison
import OAI.AlgebraicTopology.Cohomology.Singular.Stalk

/-!
# The rational derived direct-image stalk and the actual Betti fiber

The open-cochain comparison for an ambient injective resolution is
natural in the open. Applying the canonical stalk-to-fiber map yields
the comparison with actual Betti cohomology, and product charts prove
that it is an isomorphism.
-/

namespace Mumford.CurveFiberStalk

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor TopologicalSpace TopCat.Presheaf Opposite
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.CurveDerivedStalk
open Mumford.FiberBettiStalk Mumford.RationalOpenCochainComparison
open OAI.AlgebraicTopology.Cohomology.Singular
open MumfordUpstream.PresheafExtensionSectionHomology MumfordUpstream.RationalResolutionDerivedGlobal
open MumfordUpstream.CurveBettiGlobalComparison
open OAI.AlgebraicTopology.DeRham.Comparison.RationalSheafForget

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private abbrev Coeff := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ

local instance rationalHasSheafify (X : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology X) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _

private def pushedUnderlying {X S : TopCat.{0}} (f : X ⟶ S) : RationalSheaves X ⥤ S.Presheaf Coeff :=
  rationalSheafPushforward f ⋙ TopCat.Sheaf.forget Coeff S

local instance {X S : TopCat.{0}} (f : X ⟶ S) : (pushedUnderlying f).Additive where
  map_add := rfl

private abbrev pushedNat {X S : TopCat.{0}} (f : X ⟶ S)
    (I : InjectiveResolution (constantRationalSheaf X)) :=
  ((pushedUnderlying f).mapHomologicalComplex (.up ℕ)).obj I.cocomplex

private def openCohomologyComparison {X S : TopCat.{0}} (f : X ⟶ S) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (I : InjectiveResolution (constantRationalSheaf X)) (n : ℕ) :
    fiberBettiPresheaf f n ≅ (pushedNat f I).asFunctor ⋙ HomologicalComplex.homologyFunctor Coeff (.up ℕ) n :=
  NatIso.ofComponents (fun U => by
    let V := (Opens.map f).obj U.unop
    have h := openToInjective_quasiIso I V
    exact isoOfQuasiIsoAt (openToInjective I V) n) (fun {U V} r => by
    have h := congrArg (fun a => HomologicalComplex.homologyMap a n)
      (openToInjective_naturality I ((Opens.map f).map r.unop))
    rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at h
    exact h)

/-- Over all opens, ordinary rational Betti cohomology is naturally the
section cohomology presheaf of the native direct-image model. -/
def directImageModelBettiPresheafIso {X S : TopCat.{0}} (f : X ⟶ S) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (I : InjectiveResolution (constantRationalSheaf X)) (n : ℕ) :
    fiberBettiPresheaf f n ≅ directImageModelPresheaf f (ofInjectiveResolution X I) (n : ℤ) := by
  let e := ComplexShape.embeddingUpNat
  let E := OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso
    (pushedUnderlying f) I.cocomplex e
  let E' := (HomologicalComplex.homologyFunctor (S.Presheaf Coeff) (.up ℤ) (n : ℤ)).mapIso E
  exact openCohomologyComparison f I n ≪≫ Stalk.openCohomologyPresheafIso (pushedNat f I) n ≪≫
    ((pushedNat f I).extendHomologyIso e (j := n) (j' := (n : ℤ)) rfl).symm ≪≫ E'.symm

/-- The actual stalk of the rational higher direct image. -/
abbrev directImageStalk {X S : TopCat.{0}} (f : X ⟶ S) (n : ℕ) (s : S) : Coeff :=
  (stalkFunctor Coeff s).obj (((DerivedCategory.Plus.homologyFunctor (RationalSheaves S) (n : ℤ)).obj
    (directImageConstant f)).1)

/-- The natural identification of the native derived stalk with the
stalk of the ordinary Betti restriction presheaf. -/
def directImageBettiStalkIso {X S : TopCat.{0}} (f : X ⟶ S) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (I : InjectiveResolution (constantRationalSheaf X)) (n : ℕ) (s : S) :
    directImageStalk f n s ≅ (fiberBettiPresheaf f n).stalk s :=
  directImageStalkModelIso f (ofInjectiveResolution X I) (n : ℤ) s ≪≫
    (stalkFunctor Coeff s).mapIso (directImageModelBettiPresheafIso f I n).symm

/-- The map from the native higher direct-image stalk to the actual
fiber's rational Betti cohomology. -/
def derivedStalkToFiberBetti {X S : TopCat.{0}} (f : X ⟶ S) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (I : InjectiveResolution (constantRationalSheaf X)) (n : ℕ) (s : S) :
    directImageStalk f n s ⟶ Basic.singularCohomology Q (fiberSpace f s) n :=
  (directImageBettiStalkIso f I n s).hom ≫ stalkToFiberBetti f s n

/-- The actual higher direct-image stalk is identified with the actual
fiber Betti group under a basis of contractible product charts. -/
theorem derivedStalkToFiberBetti_isIso {X S : TopCat.{0}} (f : X ⟶ S) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (I : InjectiveResolution (constantRationalSheaf X)) (n : ℕ) (s : S)
    (hbasis : ∀ (V : Opens S), s ∈ V → ∃ (U : Opens S) (hs : s ∈ U), U ≤ V ∧ Nonempty (ProductChart f s U hs)) :
    IsIso (derivedStalkToFiberBetti f I n s) := by
  have := stalkToFiberBetti_isIso f s n hbasis
  unfold derivedStalkToFiberBetti
  infer_instance

/-- The comparison sends every ordinary cohomology germ, expressed in
the actual injective model, to restriction along the actual fiber inclusion. -/
theorem derivedStalkToFiberBetti_germ {X S : TopCat.{0}} (f : X ⟶ S) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (I : InjectiveResolution (constantRationalSheaf X)) (n : ℕ) (s : S) (U : Opens S) (hs : s ∈ U) :
    (fiberBettiPresheaf f n).germ U s hs ≫ (directImageBettiStalkIso f I n s).inv ≫
        derivedStalkToFiberBetti f I n s = Functor.singularCohomologyPullback Q (fiberToOpen f s U hs) n := by
  rw [derivedStalkToFiberBetti, Iso.inv_hom_id_assoc, germ_stalkToFiberBetti]

/-- The associated higher direct-image sheaf, with the actual Betti
restriction presheaf as its sheafification. -/
def directImageBettiSheafIso {X S : TopCat.{0}} (f : X ⟶ S) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (I : InjectiveResolution (constantRationalSheaf X)) (n : ℕ) :
    (DerivedCategory.Plus.homologyFunctor (RationalSheaves S) (n : ℤ)).obj (directImageConstant f) ≅
      (presheafToSheaf (Opens.grothendieckTopology S) Coeff).obj (fiberBettiPresheaf f n) :=
  directImageSheafModelIso f (ofInjectiveResolution X I) (n : ℤ) ≪≫
    (presheafToSheaf (Opens.grothendieckTopology S) Coeff).mapIso (directImageModelBettiPresheafIso f I n).symm

private def bettiTopIso {X S : TopCat.{0}} (f : X ⟶ S) (n : ℕ) :
    (fiberBettiPresheaf f n).obj (op ⊤) ≅ Basic.singularCohomology Q X n :=
  OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf.singularCohomologyPresheafTopIso Q X n

/-- The ordinary rational Betti and native derived total-space groups,
identified by the same ambient injective model used at all stalks. -/
def totalBettiSheafIso {X S : TopCat.{0}} (f : X ⟶ S) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (I : InjectiveResolution (constantRationalSheaf X)) (n : ℕ) : Basic.singularCohomology Q X n ≅
      rationalSheafCohomology X (n : ℤ) (constantRationalSheaf X) :=
  (bettiTopIso f n).symm ≪≫ (directImageModelBettiPresheafIso f I n).app (op ⊤) ≪≫
    (totalCohomologyModelIso f (ofInjectiveResolution X I) (n : ℤ)).symm

private abbrev ec := ComplexShape.embeddingUpNat
private abbrev T (X : TopCat.{0}) := (⊤ : Opens X)

local instance evaluationAdditive {S : TopCat.{0}} (V : Opens S) :
    ((evaluation (Opens S)ᵒᵖ Coeff).obj (op V)).Additive where map_add := rfl

/-- Evaluation of the Betti presheaf comparison keeps the same original
comparison before and after extension of the cochain degrees. -/
theorem directImageModelBettiSection_normalized {X S : TopCat.{0}} (f : X ⟶ S)
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (I : InjectiveResolution (constantRationalSheaf X)) (n : ℕ) (V : Opens S) :
    let U := (Opens.map f).obj V
    let C := rationalSheafSectionsComplex U I.cocomplex
    let E := OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso (rationalSheafSections U) I.cocomplex ec
    (directImageModelBettiPresheafIso f I n).hom.app (op V) ≫
      (sectionModelCohomologyIso f (ofInjectiveResolution X I) V (n : ℤ)).inv =
    HomologicalComplex.homologyMap (openToInjective I U) n ≫
      (C.extendHomologyIso ec (j := n) (j' := (n : ℤ)) rfl).inv ≫
      HomologicalComplex.homologyMap E.inv (n : ℤ) := by
  intro U C E
  let j := HomologicalComplex.homologyMap (openToInjective I U) n
  have h := extendSectionHomology_normalized V (pushedUnderlying f) I.cocomplex n
  exact (Category.assoc _ _ _).trans (congrArg (j ≫ ·) h)

local instance topBettiModuleDerived : HasDerivedCategory Coeff := HasDerivedCategory.standard _
local instance topBettiSectionsRightAdjoint (X : TopCat.{0}) : (rationalGlobalSections X).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Coeff).isRightAdjoint
local instance topBettiSectionsAdditive (X : TopCat.{0}) : (rationalGlobalSections X).Additive :=
  Functor.additive_of_preserves_binary_products _
local instance topBettiSectionAdditive (X : TopCat.{0}) :
    ((sheafSections (Opens.grothendieckTopology X) Coeff).obj (op (⊤ : Opens X))).Additive where
  map_add := rfl

private abbrev Γ := rationalGlobalSections
private abbrev SΓ (X : TopCat.{0}) := rationalSheafSections (T X)
private abbrev hZ (n : ℕ) := DerivedCategory.Plus.homologyFunctor Coeff (n : ℤ)
private abbrev Hd (n : ℕ) := HomologicalComplex.homologyFunctor Coeff (.up ℤ) (n : ℤ)

def resolutionIntegerCohomologyIso {X : TopCat.{0}}
    (I : InjectiveResolution (constantRationalSheaf X)) (n : ℕ) :
    (((Γ X).mapCochainComplexPlus.obj (injectiveResolutionPlus I)).obj).homology (n : ℤ) ≅
      rationalSheafCohomology X (n : ℤ) (constantRationalSheaf X) :=
  ((DerivedCategory.homologyFunctorFactors Coeff (n : ℤ)).app _).symm ≪≫ (hZ n).mapIso (resolutionDerivedGlobalIso I)

/-- The genuine absolute comparison is computed in the same
top-open cochains and original injective resolution, regardless of
the ambient map used in the stalk construction. -/
theorem totalBettiSheafIso_normalized_top {X S : TopCat.{0}} (f : X ⟶ S) [LocallyPathConnectedSpace X]
    [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (I : InjectiveResolution (constantRationalSheaf X)) (n : ℕ) :
    let U := T X
    let C := rationalSheafSectionsComplex U I.cocomplex
    (totalBettiSheafIso f I n).hom =
      (OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf.singularCohomologyPresheafTopIso Q X n).inv ≫
      HomologicalComplex.homologyMap (openToInjective I U) n ≫
      (C.extendHomologyIso ec (j := n) (j' := (n : ℤ)) rfl).inv ≫
      HomologicalComplex.homologyMap (sectionsExtendIso I.cocomplex).inv.hom (n : ℤ) ≫
      (resolutionIntegerCohomologyIso I n).hom := by
  intro U C
  let h := (injectiveResolutionToSingle_eq_constant I).symm
  let E := OAI.Algebra.Homology.MapExtend.HomologicalComplex.mapExtendCanonicalIso (SΓ X) I.cocomplex ec
  let J₀ := (injectiveResolutionPlus I).obj
  let G := SΓ X
  let : G.Additive := ⟨by intros; rfl⟩
  let eΓ : Γ X ≅ G := rationalGlobalSections_topIso X
  let e := (NatIso.mapHomologicalComplex eΓ (.up ℤ)).app J₀
  let w := sectionsExtendIso I.cocomplex
  have he : e.inv ≫ w.hom.hom = E.hom := by
    have hW : w.hom.hom = e.hom ≫ E.hom := sectionsExtendIso_map_hom I.cocomplex
    rw [hW, e.inv_hom_id_assoc]
  have hw : E.inv ≫ e.inv = w.inv.hom := by
    apply (cancel_mono w.hom.hom).mp
    rw [Category.assoc, he, E.inv_hom_id]
    exact (CochainComplex.Plus.ι Coeff).congr_map w.inv_hom_id |>.symm
  let d := ofInjectiveResolution X I
  let B := bettiTopIso f n
  have hT : (totalCohomologyModelIso f d (n : ℤ)).inv =
    (sectionModelCohomologyIso f d ⊤ (n : ℤ)).inv ≫ HomologicalComplex.homologyMap e.inv (n : ℤ) ≫
      (resolutionIntegerCohomologyIso I n).hom := by
    simp only [totalCohomologyModelIso, resolutionIntegerCohomologyIso, resolutionDerivedGlobalIso,
      Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, Functor.mapIso_inv, Functor.mapIso_hom,
      Category.assoc]
    rw [show d.resolve.hom = _ from h]
    rfl
  rw [show (totalBettiSheafIso f I n).hom = B.inv ≫ (directImageModelBettiPresheafIso f I n).hom.app (op ⊤) ≫
    (totalCohomologyModelIso f d (n : ℤ)).inv from rfl, hT]
  rw [← Category.assoc ((directImageModelBettiPresheafIso f I n).hom.app (op ⊤)), directImageModelBettiSection_normalized]
  simp only [Category.assoc]
  rw [← HomologicalComplex.homologyMap_comp_assoc]
  exact congrArg (fun a => B.inv ≫ HomologicalComplex.homologyMap (openToInjective I U) n ≫
    (C.extendHomologyIso ec (j := n) (j' := (n : ℤ)) rfl).inv ≫
    HomologicalComplex.homologyMap a (n : ℤ) ≫ (resolutionIntegerCohomologyIso I n).hom) hw

/-- The canonical germ of a total-space cohomology class, expressed in
the native injective model of the higher direct image. -/
def totalCohomologyToDerivedStalk {X S : TopCat.{0}} (f : X ⟶ S)
    (I : InjectiveResolution (constantRationalSheaf X)) (n : ℕ) (s : S) :
    rationalSheafCohomology X (n : ℤ) (constantRationalSheaf X) ⟶ directImageStalk f n s :=
  (totalCohomologyModelIso f (ofInjectiveResolution X I) (n : ℤ)).hom ≫
    (directImageModelPresheaf f (ofInjectiveResolution X I) (n : ℤ)).germ ⊤ s (by trivial) ≫
    (directImageStalkModelIso f (ofInjectiveResolution X I) (n : ℤ) s).inv

/-- The actual fiber inclusion into the original total space. -/
def fiberInclusion {X S : TopCat.{0}} (f : X ⟶ S) (s : S) : fiberSpace f s ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The global-to-stalk map evaluated in the actual fiber is the actual
Betti pullback of the geometric fiber inclusion. -/
theorem totalCohomologyToDerivedStalk_fiber {X S : TopCat.{0}} (f : X ⟶ S)
    [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
    (I : InjectiveResolution (constantRationalSheaf X)) (n : ℕ) (s : S) :
    (totalBettiSheafIso f I n).hom ≫ totalCohomologyToDerivedStalk f I n s ≫
        derivedStalkToFiberBetti f I n s = Functor.singularCohomologyPullback Q (fiberInclusion f s) n := by
  let e := directImageModelBettiPresheafIso f I n
  let D := directImageStalkModelIso f (ofInjectiveResolution X I) (n : ℤ) s
  let T := totalCohomologyModelIso f (ofInjectiveResolution X I) (n : ℤ)
  change (bettiTopIso f n).inv ≫ e.hom.app (op ⊤) ≫ T.inv ≫
    (T.hom ≫ (directImageModelPresheaf f (ofInjectiveResolution X I) (n : ℤ)).germ ⊤ s (by trivial) ≫ D.inv) ≫
    (D.hom ≫ (stalkFunctor Coeff s).map e.inv ≫ stalkToFiberBetti f s n) = _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hcancel : (stalkFunctor Coeff s).map e.hom ≫ (stalkFunctor Coeff s).map e.inv ≫
      stalkToFiberBetti f s n = stalkToFiberBetti f s n :=
    ((stalkFunctor Coeff s).mapIso e).hom_inv_id_assoc _
  rw [← stalkFunctor_map_germ_assoc, hcancel]
  rw [germ_stalkToFiberBetti]
  change Functor.singularCohomologyPullback Q (Opens.inclusionTopIso X).hom n ≫
    Functor.singularCohomologyPullback Q (fiberToOpen f s ⊤ (by trivial)) n = _
  rw [← Functor.singularCohomologyPullback_comp]
  rfl

#print axioms directImageModelBettiPresheafIso
#print axioms derivedStalkToFiberBetti_isIso
#print axioms derivedStalkToFiberBetti_germ
#print axioms directImageBettiSheafIso
#print axioms totalCohomologyToDerivedStalk_fiber

end

end Mumford.CurveFiberStalk
