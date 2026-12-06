import MumfordUpstream.FamilyBettiPullback
import MumfordUpstream.CurveSurfaceBettiNormalization

/-! The native family pullback induces the original pullback on global
Betti classes. -/

namespace MumfordUpstream.FamilyBettiPullback

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward Mumford.CurveFiberStalk
open MumfordUpstream.CurveBettiCochainModel MumfordUpstream.CurveBettiGlobalComparison
open MumfordUpstream.CurveSurfaceDerivedGlobal MumfordUpstream.CurveSurfaceBettiNormalization
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.DeRham.Comparison.RationalSheafForget
open OAI.AlgebraicTopology.DeRham.Comparison.SingularPresheaf

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private abbrev R := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev K := Basic.singularCochains Q
private abbrev pull := @Functor.singularPullback ℚ _ Q
private abbrev eNat := ComplexShape.embeddingUpNat

local instance (S : TopCat.{0}) : HasDerivedCategory (RationalSheaves S) :=
  HasDerivedCategory.standard _
local instance : HasDerivedCategory R := HasDerivedCategory.standard _
local instance (S : TopCat.{0}) : (rationalGlobalSections S).IsRightAdjoint :=
  (constantSheafΓAdj (Opens.grothendieckTopology S) R).isRightAdjoint
local instance (S : TopCat.{0}) : (rationalGlobalSections S).Additive :=
  Functor.additive_of_preserves_binary_products _
local instance (S : TopCat.{0}) : (rationalSheafSections (⊤ : Opens S)).Additive where
  map_add := rfl

private abbrev Γ (S : TopCat.{0}) := rationalGlobalSections S
private abbrev ΓD (S : TopCat.{0}) := derivedRationalGlobalSections S
private abbrev Qs (S : TopCat.{0}) := DerivedCategory.Plus.Q (C := RationalSheaves S)
private abbrev Qm := DerivedCategory.Plus.Q (C := R)
private abbrev extendPlus {C : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    {L M : CochainComplex C ℕ} (u : L ⟶ M) :
    (⟨L.extend eNat, ⟨0,inferInstance⟩⟩ : CochainComplex.Plus C) ⟶
    (⟨M.extend eNat, ⟨0,inferInstance⟩⟩ : CochainComplex.Plus C) :=
  ⟨extendMap u eNat⟩

variable {X Y S : TopCat.{0}} {f : X ⟶ S} {g : Y ⟶ S} (a : Y ⟶ X)
  (w : a ≫ f = g)

private theorem bettiGlobalSectionMap_familyPullback :
    bettiGlobalSectionMap f ≫ (Γ S).mapCochainComplexPlus.map (familyBettiPlusPullback a w) =
      extendPlus (pull (mapOnPreimages a w ⊤)) ≫ bettiGlobalSectionMap g := by
  let v := familyBettiSheafPullback a w
  let e := sectionsExtendIso (bettiSheafComplex f)
  let e' := sectionsExtendIso (bettiSheafComplex g)
  apply (cancel_mono e'.hom).mp
  have h := sectionsExtendIso_naturality v
  change (Γ S).mapCochainComplexPlus.map (familyBettiPlusPullback a w) ≫ e'.hom =
    e.hom ≫ extendPlus (((rationalSheafSections (⊤ : Opens S)).mapHomologicalComplex (.up ℕ)).map v) at h
  rw [Category.assoc, h]
  change extendPlus (bettiSectionMap f (⊤ : Opens S)) ≫ e.inv ≫ e.hom ≫ _ =
    extendPlus (pull (mapOnPreimages a w ⊤)) ≫
      extendPlus (bettiSectionMap g (⊤ : Opens S)) ≫ e'.inv ≫ e'.hom
  simp only [Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  apply (CochainComplex.Plus.ι R).map_injective
  change extendMap (bettiSectionMap f (⊤ : Opens S)) eNat ≫
      extendMap (((rationalSheafSections (⊤ : Opens S)).mapHomologicalComplex (.up ℕ)).map v) eNat =
    extendMap (pull (mapOnPreimages a w ⊤)) eNat ≫ extendMap (bettiSectionMap g (⊤ : Opens S)) eNat
  rw [← extendMap_comp, ← extendMap_comp, bettiSectionMap_familyPullback a w]

private theorem bettiGlobalToDerived_familyPullback :
    bettiGlobalToDerived f ≫ (ΓD S).map ((Qs S).map (familyBettiPlusPullback a w)) =
      Qm.map (extendPlus (pull (mapOnPreimages a w ⊤))) ≫ bettiGlobalToDerived g := by
  let η := (Γ S).rightDerivedFunctorPlusUnit
  let P := familyBettiPlusPullback a w
  have h : Qm.map ((Γ S).mapCochainComplexPlus.map P) ≫ η.app (bettiPlusComplex g) =
      η.app (bettiPlusComplex f) ≫ (ΓD S).map ((Qs S).map P) := η.naturality P
  change (Qm.map (bettiGlobalSectionMap f) ≫ η.app (bettiPlusComplex f)) ≫ _ =
    Qm.map (extendPlus (pull (mapOnPreimages a w ⊤))) ≫
      Qm.map (bettiGlobalSectionMap g) ≫ η.app (bettiPlusComplex g)
  rw [Category.assoc, ← h, ← Functor.map_comp_assoc, bettiGlobalSectionMap_familyPullback a w,
    Functor.map_comp, Category.assoc]

variable [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  [LocallyPathConnectedSpace Y] [StronglyLocallyContractibleSpace Y] [MetrizableSpace Y]
  (I : InjectiveResolution (constantRationalSheaf X)) (J : InjectiveResolution (constantRationalSheaf Y))

/-- Derived global sections of the actual family pullback are induced by
singular pullback on the original total spaces. -/
theorem nativeBettiGlobalIso_familyPullback :
    (nativeBettiGlobalIso f I).hom ≫ (ΓD S).map (familyDerivedPullback a w I J) =
      Qm.map (extendPlus (pull (mapOnPreimages a w ⊤))) ≫ (nativeBettiGlobalIso g J).hom := by
  let e := bettiDerivedImageIso f I
  let e' := bettiDerivedImageIso g J
  let p := (Qs S).map (familyBettiPlusPullback a w)
  change (bettiGlobalToDerived f ≫ (ΓD S).map e.hom) ≫ (ΓD S).map (e.inv ≫ p ≫ e'.hom) =
      Qm.map (extendPlus (pull (mapOnPreimages a w ⊤))) ≫ bettiGlobalToDerived g ≫ (ΓD S).map e'.hom
  rw [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_assoc, Functor.map_comp,
    ← Category.assoc, bettiGlobalToDerived_familyPullback a w, Category.assoc]

#print axioms nativeBettiGlobalIso_familyPullback

end

end MumfordUpstream.FamilyBettiPullback
