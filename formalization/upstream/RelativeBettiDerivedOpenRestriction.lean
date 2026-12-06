import MumfordUpstream.RelativeBettiInjectiveRestriction
import MumfordUpstream.InvariantOpenDerivedSupportBetti
import MumfordUpstream.SupportedDerivedRestriction

/-! Open restriction of the normalized relative Betti comparison in the
bounded-below derived category. -/

namespace MumfordUpstream.RelativeBettiDerivedOpenRestriction

open CategoryTheory TopologicalSpace Opposite HomologicalComplex
open OAI.AlgebraicTopology OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.NestedLocalization.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.DerivedSectionsLocalization.TopCat.Sheaf
open MumfordUpstream.CubicSupportBetti MumfordUpstream.FlasqueSectionTruncation
open MumfordUpstream.SupportedInjectiveCohomologyDeck MumfordUpstream.SupportedRestriction
open MumfordUpstream.InvariantOpenRelativeBettiDeck MumfordUpstream.InvariantOpenDerivedSupportBetti
open MumfordUpstream.RelativeBettiInjectiveRestriction
open MumfordUpstream.SupportedDerivedRestriction

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev C := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev UQ : C ⥤ Ab := forget₂ _ _
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab

local instance (X : TopCat.{0}) : HasDerivedCategory (ASh X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory Ab := HasDerivedCategory.standard _

private abbrev Γ (X : TopCat.{0}) := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
private abbrev qS (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := ASh X)
private abbrev qA := DerivedCategory.Plus.Q (C := Ab)
private abbrev H (n : ℤ) := DerivedCategory.Plus.homologyFunctor Ab n
private abbrev G (X : TopCat.{0}) (n : ℤ) := (Γ X).rightDerivedFunctorPlus ⋙ H n

/-- The derived section comparison is natural for maps of bounded-below
flasque models. -/
theorem flasqueSectionComparison_naturality
    {X : TopCat.{0}} {K L : CochainComplex.Plus (ASh X)} (f : K ⟶ L) (n a : ℤ)
    [K.obj.IsStrictlyGE a] [L.obj.IsStrictlyGE a]
    (hK : ∀ j, (K.obj.X j).IsFlasque) (hL : ∀ j, (L.obj.X j).IsFlasque) :
    (G X n).map ((qS X).map f) ≫ (sectionComparison X L n a hL).hom =
      (sectionComparison X K n a hK).hom ≫ homologyMap (((Γ X).mapCochainComplexPlus.map f).hom) n := by
  let F := Γ X
  let p := F.rightDerivedFunctorPlusUnit.app K
  let r := F.rightDerivedFunctorPlusUnit.app L
  let : IsIso p := globalUnit_isIso_of_flasque K a hK
  let : IsIso r := globalUnit_isIso_of_flasque L a hL
  let m := F.mapCochainComplexPlus.map f
  have hn : qA.map m ≫ r = p ≫ F.rightDerivedFunctorPlus.map ((qS X).map f) :=
    F.rightDerivedFunctorPlusUnit.naturality f
  have hr : F.rightDerivedFunctorPlus.map ((qS X).map f) ≫ inv r = inv p ≫ qA.map m := by
    apply (cancel_epi p).1
    rw [← Category.assoc, ← hn, Category.assoc, IsIso.hom_inv_id, Category.comp_id, IsIso.hom_inv_id_assoc]
  let D := DerivedCategory.homologyFunctorFactors Ab n
  change (H n).map (F.rightDerivedFunctorPlus.map ((qS X).map f)) ≫ (H n).map (inv r) ≫ D.hom.app _ =
    ((H n).map (inv p) ≫ D.hom.app _) ≫ homologyMap m.hom n
  rw [← (H n).map_comp_assoc, hr, (H n).map_comp_assoc, Category.assoc]
  exact congrArg ((H n).map (inv p) ≫ ·) (D.hom.naturality m.hom)

variable (X : TopCat.{0}) {O V : Opens X} (h : O ≤ V)

private abbrev I := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex X
private abbrev S (O : Opens X) : CochainComplex.Plus (ASh X) :=
  ⟨supportedInjectiveComplex X O, ⟨0,inferInstance⟩⟩
private abbrev N : CochainComplex.Plus (ASh X) :=
  (sheafSectionsBetweenOpens X h).mapCochainComplexPlus.obj ⟨I X,⟨0,inferInstance⟩⟩

local instance nestedSupportedModel_strictlyGE : (N X h).obj.IsStrictlyGE 0 := by
  change CochainComplex.IsStrictlyGE
    (((sheafSectionsBetweenOpens X h).mapHomologicalComplex (.up ℤ)).obj (I X)) 0
  infer_instance

private abbrev r : S X O ⟶ N X h :=
  ⟨(nestedSupportRestrictionComplexShortComplex X h (I X)).g⟩

private theorem ambientSupportedModel_flasque (O : Opens X) (i : ℤ) : ((S X O).obj.X i).IsFlasque := by
  let : ((I X).X i).IsFlasque := InjectiveFlasque.TopCat.injective_isFlasque X _
  exact FlasqueSections.TopCat.Sheaf.sheafSectionsSupportedOutside_isFlasque X O _

private theorem nestedSupportedModel_flasque (i : ℤ) : ((N X h).obj.X i).IsFlasque := by
  let s := (S X O).obj.X i
  let d := supportRestrictionToNestedIso X h ((I X).X i)
  let hs : s.IsFlasque := ambientSupportedModel_flasque X O i
  let hf : ((openRestrictionPushforward X V).obj ((sheafSectionsSupportedOutside X O).obj
    ((I X).X i))).IsFlasque := ⟨fun f => by
    change Epi (s.presheaf.map _)
    exact hs.epi _⟩
  exact FlasqueQuasiIso.TopCat.IsFlasque.of_iso d.symm

variable [T2Space X] [∀ W : Opens X, ParacompactSpace W] (hX : ContractibleNeighborhoodBasis X)

/-- The normalized derived support comparison restricts by the genuine
nested-support morphism and then by restriction in the fixed ambient model. -/
theorem relativeBettiDerivedSupportIso_nested (n : ℕ) :
    (relativeBettiDerivedSupportIso X O n hX).hom ≫
      (G X (n : ℤ)).map ((qS X).map (r X h)) ≫
      (sectionComparison X (N X h) (n : ℤ) 0 (nestedSupportedModel_flasque X h)).hom ≫
      (homologyMapIso (nestedSupportSectionsIso O h (I X)) (n : ℤ)).hom =
    UQ.map ((relativeCohomologyPresheafTopIso Q X (O : Set X) n).inv ≫
      homologyMap ((relativeCochainPresheaf Q X (O : Set X)).map (Opens.infLELeft ⊤ V).op) n) ≫
      (relativeBettiToInjectiveSectionsIsoOn hX O (⊤ ⊓ V) n).hom := by
  let b := relativeBettiDerivedSupportIso X O n hX
  let t := relativeCohomologyPresheafTopIso Q X (O : Set X) n
  let e := sectionComparison X (S X O) (n : ℤ) 0 (ambientSupportedModel_flasque X O)
  let m := homologyMap (((Γ X).mapCochainComplexPlus.map (r X h)).hom) (n : ℤ)
  let d := (homologyMapIso (nestedSupportSectionsIso O h (I X)) (n : ℤ)).hom
  let u := (relativeBettiToInjectiveSectionsIso n hX O).hom
  let g := homologyMap ((relativeCochainPresheaf Q X (O : Set X)).map (Opens.infLELeft ⊤ V).op) n
  let z := (relativeBettiToInjectiveSectionsIsoOn hX O (⊤ ⊓ V) n).hom
  have h₁ : b.hom ≫ e.hom = UQ.map t.inv ≫ u :=
    relativeBettiDerivedSupportIso_hom_section X O n hX
  have h₂ : UQ.map g ≫ z = u ≫ m ≫ d := relativeBettiToInjectiveSectionsIso_nested hX O h n
  rw [← Category.assoc ((G X (n : ℤ)).map _) _ _,
    flasqueSectionComparison_naturality (r X h) (n : ℤ) 0 (ambientSupportedModel_flasque X O)
      (nestedSupportedModel_flasque X h), Category.assoc, ← Category.assoc b.hom, h₁, Category.assoc,
    ← h₂, ← Category.assoc, ← UQ.map_comp]

local instance supportOpenPullbackAdditive : (V.isOpenEmbedding.sheafPullback Ab).Additive :=
  OpenRestriction.TopCat.openSheafRestriction_additive X V
local instance supportOpenPushforwardAdditive : (TopCat.Sheaf.pushforward Ab V.inclusion').Additive :=
  ⟨by intros; rfl⟩
local instance supportOpenDerived : HasDerivedCategory (ASh (TopCat.of V)) :=
  HasDerivedCategory.standard _

private abbrev K : CochainComplex.Plus (ASh X) := ⟨I X, ⟨0,inferInstance⟩⟩
private abbrev P := TopCat.Sheaf.pushforward Ab V.inclusion'
private abbrev R := V.isOpenEmbedding.sheafPullback Ab
private abbrev L := ((sheafSectionsSupportedOutside X O ⋙ R X (V := V)).mapCochainComplexPlus).obj (K X)
private abbrev e := supportedRestrictionDerivedIso X h (K X) 0
  (fun n => InjectiveFlasque.TopCat.injective_isFlasque X ((I X).X n))

/-- The comparison on the larger open, using restriction of the original
ambient supported resolution and the actual derived direct image. -/
def relativeBettiToRestrictedDerivedSupportIso (n : ℕ) :
    UQ.obj ((relativeCohomologyPresheaf Q X (O : Set X) n).obj (op (⊤ ⊓ V))) ≅
      (G X (n : ℤ)).obj ((P X (V := V)).rightDerivedFunctorPlus.obj
        ((qS (TopCat.of V)).obj (L X (O := O)))) :=
  relativeBettiToInjectiveSectionsIsoOn hX O (⊤ ⊓ V) n ≪≫
    (homologyMapIso (nestedSupportSectionsIso O h (I X)) (n : ℤ)).symm ≪≫
    (sectionComparison X (N X h) (n : ℤ) 0 (nestedSupportedModel_flasque X h)).symm ≪≫
    (G X (n : ℤ)).mapIso (e X h)

/-- This comparison reads restriction of the ordinary relative class by
the genuine support arrow into the derived image of the larger open. -/
theorem relativeBettiToRestrictedDerivedSupportIso_restrict (n : ℕ) :
    (relativeBettiDerivedSupportIso X O n hX).hom ≫
      (G X (n : ℤ)).map ((qS X).map (r X h) ≫ (e X h).hom) =
    UQ.map ((relativeCohomologyPresheafTopIso Q X (O : Set X) n).inv ≫
      homologyMap ((relativeCochainPresheaf Q X (O : Set X)).map (Opens.infLELeft ⊤ V).op) n) ≫
      (relativeBettiToRestrictedDerivedSupportIso X h hX n).hom := by
  let h₀ := relativeBettiDerivedSupportIso_nested X h hX n
  let c := sectionComparison X (N X h) (n : ℤ) 0 (nestedSupportedModel_flasque X h)
  let d := homologyMapIso (nestedSupportSectionsIso O h (I X)) (n : ℤ)
  have h₁ := congrArg (· ≫ d.inv ≫ c.inv ≫ (G X (n : ℤ)).map (e X h).hom) h₀
  simpa only [c,d,relativeBettiToRestrictedDerivedSupportIso,Functor.map_comp,
    Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,Category.assoc,Iso.hom_inv_id_assoc] using h₁

#print axioms relativeBettiDerivedSupportIso_nested
#print axioms relativeBettiToRestrictedDerivedSupportIso_restrict

end
end MumfordUpstream.RelativeBettiDerivedOpenRestriction
