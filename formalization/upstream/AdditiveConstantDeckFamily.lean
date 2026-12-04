import MumfordUpstream.DerivedCompositeShift
import MumfordUpstream.DerivedExactCompositeCohomology
import OAI.AlgebraicTopology.Support.SheafCohomology

/-! # Geometric deck comparison for the constant sheaf functor in all degrees -/

namespace MumfordUpstream.AdditiveConstantDeckFamily

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Mumford.DeligneIntersectionComplex MumfordUpstream.DerivedCompositeShift
open MumfordUpstream.DerivedExactCompositeCohomology MumfordUpstream.DerivedExactCohomologyFunctor
open OAI.AlgebraicTopology.Support.SheafCohomology.TopCat.Sheaf

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

local instance (priority := 2000) standardDerivedShift {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A] (F : A ⥤ B) [F.Additive] :
    F.rightDerivedFunctorPlus.CommShift ℤ := standardRightDerivedCommShift F

private abbrev Ab := AddCommGrpCat.{0}
private abbrev AS (X : TopCat.{0}) := X.Sheaf Ab
local instance additiveHasDerived (X : TopCat.{0}) : HasDerivedCategory (AS X) := HasDerivedCategory.standard _
local instance additiveSheafHasDerived (X : TopCat.{0}) :
    HasDerivedCategory (CategoryTheory.Sheaf (Opens.grothendieckTopology X) Ab) := HasDerivedCategory.standard _
local instance groupHasDerived : HasDerivedCategory Ab := HasDerivedCategory.standard _

variable {X : TopCat.{0}} (e : X ≅ X)
private abbrev P := TopCat.Sheaf.pushforward Ab e.hom
private abbrev F (X : TopCat.{0}) : Ab ⥤ AS X := constantSheaf (Opens.grothendieckTopology X) Ab
local instance constantAdditive (X : TopCat.{0}) : (F X).Additive :=
  inferInstanceAs ((constantSheaf (Opens.grothendieckTopology X) Ab).Additive)
local instance constantPreservesFiniteLimits (X : TopCat.{0}) : PreservesFiniteLimits (F X) :=
  inferInstanceAs (PreservesFiniteLimits (Functor.const (Opens X)ᵒᵖ ⋙
    presheafToSheaf (Opens.grothendieckTopology X) Ab))
local instance constantIsLeftAdjoint (X : TopCat.{0}) : (F X).IsLeftAdjoint :=
  (constantSheafAdj (Opens.grothendieckTopology X) Ab (isTerminalTop : IsTerminal (⊤ : Opens X))).isLeftAdjoint
local instance P_additive : (P e).Additive where map_add := by intros; rfl
local instance P_equivalence : (P e).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (P e) (TopCat.Sheaf.pushforward Ab e.inv)
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) e.hom_inv_id.symm))
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) e.inv_hom_id))).isEquivalence_functor

private theorem constantDeckNaturality {A B : Ab} (f : A ⟶ B) :
    (F X).map f ≫ constantRestriction e.hom B = constantRestriction e.hom A ≫ (P e).map ((F X).map f) := by
  apply Sheaf.hom_ext_iff.mpr
  apply sheafify_hom_ext
  · exact ((P e).obj ((F X).obj B)).property
  · let J := Opens.grothendieckTopology X
    let s : (Opens X)ᵒᵖ ⥤ (Opens X)ᵒᵖ := (Opens.map e.hom).op
    let t : Ab ⥤ (Opens X)ᵒᵖ ⥤ Ab := Functor.const _
    let a := Functor.whiskerLeft s (toSheafify J (t.obj A))
    let b := Functor.whiskerLeft s (toSheafify J (t.obj B))
    let c := ((F X).map f).hom
    have h₁ : toSheafify J (t.obj A) ≫ c = t.map f ≫ toSheafify J (t.obj B) :=
      (toSheafify_naturality J (t.map f)).symm
    change toSheafify J (t.obj A) ≫ c ≫ (constantRestriction e.hom B).hom =
      toSheafify J (t.obj A) ≫ (constantRestriction e.hom A).hom ≫ Functor.whiskerLeft s c
    rw [← Category.assoc, h₁, Category.assoc, toSheafify_constantRestriction,
      ← Category.assoc (toSheafify J (t.obj A)) (constantRestriction e.hom A).hom,
      toSheafify_constantRestriction]
    ext U : 2
    exact (NatTrans.congr_app h₁ (s.obj U)).symm

private theorem constantDeck_isIso (A : Ab) : IsIso (constantRestriction e.hom A) := by
  let s := TopCat.Sheaf.pushforward Ab e.inv
  let c := constantRestriction e.hom A
  let d := constantRestriction e.inv A
  have hi {f : X ⟶ X} (h : f = 𝟙 X) : IsIso (constantRestriction f A) := by
    subst f
    rw [constantRestriction_id]
    infer_instance
  have hs : IsIso (d ≫ s.map c) := (constantRestriction_comp e.hom e.inv A) ▸ hi e.hom_inv_id
  have ht : IsIso (c ≫ (P e).map d) := (constantRestriction_comp e.inv e.hom A) ▸ hi e.inv_hom_id
  let : Mono (c ≫ (P e).map d) := show Mono (@asIso _ _ _ _ _ ht).hom from inferInstance
  let : Epi (d ≫ s.map c) := show Epi (@asIso _ _ _ _ _ hs).hom from inferInstance
  let : Mono c := mono_of_mono c ((P e).map d)
  let : Epi (s.map c) := epi_of_epi d (s.map c)
  let E : AS X ≌ AS X := CategoryTheory.Equivalence.mk s (P e)
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) e.inv_hom_id.symm))
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) e.hom_inv_id))
  let : s.IsEquivalence := E.isEquivalence_functor
  let : Epi c := Functor.epi_of_epi_map s (show Epi (s.map c) from inferInstance)
  exact isIso_of_mono_of_epi c

/-- The genuine homeomorphic pullback of each constant coefficient sheaf
is natural in the coefficient group. -/
def additiveConstantDeckNatIso : F X ≅ F X ⋙ P e :=
  NatIso.ofComponents (fun A => @asIso _ _ _ _ (constantRestriction e.hom A) (constantDeck_isIso e A))
    (fun f => constantDeckNaturality e f)

/-- The actual deck pullback of a constant coefficient complex. -/
def derivedAdditiveConstantDeckNatIso : (F X).rightDerivedFunctorPlus ≅ (F X).rightDerivedFunctorPlus ⋙ (P e).rightDerivedFunctorPlus :=
  ((rightDerivedCompositionIsoOfExact (F X) (P e)).symm ≪≫
    rightDerivedNatIso (additiveConstantDeckNatIso e).symm).symm

/-- The natural deck pullback of a constant coefficient complex preserves the canonical shifts. -/
theorem derivedAdditiveConstantDeckNatIso_commShift :
    NatTrans.CommShift (derivedAdditiveConstantDeckNatIso e).hom ℤ := by
  let η := (additiveConstantDeckNatIso e).symm
  let c := (rightDerivedCompositionIsoOfExact (F X) (P e)).symm ≪≫ rightDerivedNatIso η
  let : NatTrans.CommShift c.hom ℤ := rightDerivedCompositeComparisonExact_commShift (F X) (P e) (F X) η
  exact inferInstanceAs (NatTrans.CommShift c.inv ℤ)

/-- The geometric comparison on cohomology is restriction of the actual
constant sheaf attached to the corresponding coefficient cohomology. -/
theorem derivedAdditiveConstantDeckNatIso_cohomology (A : DerivedCategory.Plus Ab) (n : ℤ) :
    let h := DerivedCategory.Plus.homologyFunctor (AS X) n
    let a := (derivedExactCohomologyNatIso (F X) n).hom.app A
    let b := (derivedExactCohomologyNatIso (P e) n).hom.app ((F X).rightDerivedFunctorPlus.obj A)
    h.map ((derivedAdditiveConstantDeckNatIso e).hom.app A) ≫ b ≫ (P e).map a =
      a ≫ (additiveConstantDeckNatIso e).hom.app ((DerivedCategory.Plus.homologyFunctor Ab n).obj A) := by
  let h := DerivedCategory.Plus.homologyFunctor (AS X) n
  let a := (derivedExactCohomologyNatIso (F X) n).hom.app A
  let b := (derivedExactCohomologyNatIso (P e) n).hom.app ((F X).rightDerivedFunctorPlus.obj A)
  let d := (additiveConstantDeckNatIso e).app ((DerivedCategory.Plus.homologyFunctor Ab n).obj A)
  let w := (derivedAdditiveConstantDeckNatIso e).app A
  have hw : h.map w.inv ≫ a = b ≫ (P e).map a ≫ d.inv :=
    exactDerivedCompositeComparison_cohomology (F X) (P e) (F X) (additiveConstantDeckNatIso e).symm n A
  apply (cancel_mono d.inv).mp
  change (h.map w.hom ≫ b ≫ (P e).map a) ≫ d.inv = (a ≫ d.hom) ≫ d.inv
  rw [Category.assoc, Category.assoc, ← hw, ← h.map_comp_assoc, w.hom_inv_id, h.map_id,
    Category.id_comp, Category.assoc, d.hom_inv_id]
  exact (Category.comp_id a).symm

#print axioms derivedAdditiveConstantDeckNatIso_commShift
#print axioms derivedAdditiveConstantDeckNatIso_cohomology

end

end MumfordUpstream.AdditiveConstantDeckFamily
