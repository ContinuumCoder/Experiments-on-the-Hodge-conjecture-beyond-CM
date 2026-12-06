import MumfordUpstream.AmbientBettiComparison
import MumfordUpstream.RationalDerivedGlobalRectangle
import MumfordUpstream.DerivedCompositeShift
import MumfordUpstream.DerivedExactCoefficientGlobalSquare

/-! Shift compatibility of the exact global-section comparisons used
for the rational closed image. -/

namespace MumfordUpstream.RationalClosedShiftComparisons

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves
open Mumford.CurveDerivedPushforward Mumford.DerivedOpenSupport
open MumfordUpstream.AmbientBettiComparison MumfordUpstream.RationalDerivedGlobalRectangle
open MumfordUpstream.DerivedCompositeShift MumfordUpstream.DerivedExactCoefficientGlobalSquare
open OAI.AlgebraicTopology.Sheaf

noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

local instance (priority := 2000) standardDerivedShift {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] (F : C ⥤ D) [F.Additive] :
    F.rightDerivedFunctorPlus.CommShift ℤ := standardRightDerivedCommShift F

private abbrev Ab := AddCommGrpCat.{0}
private abbrev Q := ModuleCat.{0} ℚ
private abbrev UQ : Q ⥤ Ab := forget₂ _ _
private abbrev U := rationalSheafForget
private abbrev L := FlasqueBoundedBelow.TopCat.IsFlasque.BoundedBelowComplex.globalSectionsFunctor
private abbrev J := rationalGlobalSections

local instance derivedAb : HasDerivedCategory Ab := HasDerivedCategory.standard _
local instance derivedQ : HasDerivedCategory Q := HasDerivedCategory.standard _
local instance derivedRatSh (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _
local instance derivedAddSh (X : TopCat.{0}) : HasDerivedCategory (TopCat.Sheaf Ab X) := HasDerivedCategory.standard _
local instance addGlobalAdditive (X : TopCat.{0}) : (L X).Additive := ⟨by intros; rfl⟩
local instance ratGlobalAdditive (X : TopCat.{0}) : (J X).Additive := by
  let T := (sheafSections (Opens.grothendieckTopology X) Q).obj (Opposite.op (⊤ : Opens X))
  let : T.Additive := ⟨by intros; rfl⟩
  exact Functor.additive_of_iso (rationalGlobalSections_topIso X).symm
local instance forgetAdditive (X : TopCat.{0}) : (U X).Additive := rationalSheafForgetAdditive X
local instance forgetPreservesInjectives (X : TopCat.{0}) : (U X).PreservesInjectiveObjects := rationalSheafForget_preservesInjectives X
local instance ratPushAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) : (rationalSheafPushforward f).Additive :=
  ⟨by intros; apply Sheaf.hom_ext; rfl⟩
local instance ratPushShift {X Y : TopCat.{0}} (f : X ⟶ Y) : (derivedRationalPushforward f).CommShift ℤ :=
  standardRightDerivedCommShift (rationalSheafPushforward f)
local instance ratGlobalShift (X : TopCat.{0}) : (derivedRationalGlobalSections X).CommShift ℤ :=
  standardRightDerivedCommShift (J X)
local instance ratGlobalForgetShift (X : TopCat.{0}) :
    (derivedRationalGlobalSections X ⋙ UQ.rightDerivedFunctorPlus).CommShift ℤ := by
  change ((J X).rightDerivedFunctorPlus ⋙ UQ.rightDerivedFunctorPlus).CommShift ℤ
  infer_instance
local instance ratPushGlobalShift {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (derivedRationalPushforward f ⋙ derivedRationalGlobalSections Y).CommShift ℤ := by
  change ((rationalSheafPushforward f).rightDerivedFunctorPlus ⋙ (J Y).rightDerivedFunctorPlus).CommShift ℤ
  infer_instance

private theorem derivedComposeInjective_inv_shift {C D E : Type*} [Category C] [Category D] [Category E]
    [Abelian C] [Abelian D] [Abelian E] [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
    [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives E]
    (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive] [F.PreservesInjectiveObjects] :
    NatTrans.CommShift (rightDerivedCompositionIsoOfPreservesInjectives F G).inv ℤ := by
  have h := rightDerivedCompositeComparison_commShift F G (F ⋙ G) (Iso.refl (F ⋙ G))
  simpa only [Iso.trans_hom,Iso.symm_hom,rightDerivedNatIso_refl_hom,Category.comp_id] using h

private theorem compShift_of_inverse {C D : Type*} [Category C] [Category D]
    [HasShift C ℤ] [HasShift D ℤ] {F G H : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ] [H.CommShift ℤ]
    (a : F ≅ G) (b : G ≅ H) (ha : NatTrans.CommShift a.hom ℤ) (hb : NatTrans.CommShift b.inv ℤ) :
    NatTrans.CommShift (a ≪≫ b).hom ℤ := by
  letI : NatTrans.CommShift a.hom ℤ := ha
  letI : NatTrans.CommShift b.symm.hom ℤ := hb
  letI : NatTrans.CommShift b.hom ℤ := NatTrans.CommShift.of_iso_inv b.symm ℤ
  exact NatTrans.CommShift.comp a.hom b.hom ℤ

/-- The two normalized global comparisons for the rational direct image agree. -/
theorem rationalDerivedSectionsImageIso_eq_sections {X Y : TopCat.{0}} (f : X ⟶ Y) :
    rationalDerivedSectionsImageIso f = derivedSections_pushforwardIso f := by
  rfl

/-- Closed rational direct image and global sections preserve the canonical degree shift. -/
theorem rationalDerivedSectionsImageIso_commShift {X Y : TopCat.{0}} (f : X ⟶ Y) :
    NatTrans.CommShift (rationalDerivedSectionsImageIso f).hom ℤ := by
  let P := rationalSheafPushforward f
  let : P.Additive := ⟨by intros; apply Sheaf.hom_ext; rfl⟩
  let : P.PreservesInjectiveObjects := rationalPushforward_preservesInjectives f
  exact rightDerivedCompositeComparison_commShift P (J Y) (J X) (rationalGlobalSections_pushforwardIso f)

/-- Forgetting rational scalars and taking global sections commute with the canonical degree shift. -/
theorem forgetDerivedGammaIso_commShift (X : TopCat.{0}) :
    NatTrans.CommShift (forgetDerivedGammaIso X).hom ℤ := by
  let e : J X ⋙ UQ ≅ U X ⋙ L X :=
    Functor.isoWhiskerRight (rationalGlobalSections_topIso X) UQ ≪≫ Iso.refl _
  let a := (rightDerivedCompositionIsoOfExact (J X) UQ).symm ≪≫ rightDerivedNatIso e
  let b := rightDerivedCompositionIsoOfPreservesInjectives (U X) (L X)
  have ha : NatTrans.CommShift a.hom ℤ := rightDerivedCompositeComparisonExact_commShift (J X) UQ (U X ⋙ L X) e
  have hb : NatTrans.CommShift b.inv ℤ := derivedComposeInjective_inv_shift (U X) (L X)
  have h : forgetDerivedGammaIso X = a ≪≫ b := by
    apply Iso.ext
    apply NatTrans.ext
    funext K
    simp only [forgetDerivedGammaIso,a,b,Iso.trans_hom,NatTrans.comp_app,Category.assoc]
    rfl
  rw [h]
  exact compShift_of_inverse a b ha hb

#print axioms rationalDerivedSectionsImageIso_eq_sections
#print axioms rationalDerivedSectionsImageIso_commShift
#print axioms forgetDerivedGammaIso_commShift

end
end MumfordUpstream.RationalClosedShiftComparisons
