import MumfordUpstream.CubicGeometricSupportTruncation
import MumfordUpstream.CubicSupportDeligneComparison
import MumfordUpstream.DerivedExplicitCohomology
import MumfordUpstream.InvariantOpenSupportSheafCohomology

/-! # The degree-two orientation of the actual compact supported complex -/

namespace MumfordUpstream.CubicSupportOrientationCohomology

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.RationalCoefficientSheaves Mumford.DerivedOpenSupport
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAdditiveSupportDeck
open MumfordUpstream.CubicGeometricSupportTruncation MumfordUpstream.CubicSupportDeligneComparison
open MumfordUpstream.CubicSupportExcision MumfordUpstream.CubicInjectiveOrientationDeck
open MumfordUpstream.SupportedInjectiveCohomologyDeck MumfordUpstream.SingularResolutionDeck
open MumfordUpstream.InvariantOpenRelativeBettiDeck MumfordUpstream.DerivedExplicitCohomology
open MumfordUpstream.InvariantOpenSupportSheafCohomology
open MumfordUpstream.DerivedExactCohomologyFunctor MumfordUpstream.CubicSingularOrientationDeck
open OAI.AlgebraicTopology.Sheaf OAI.AlgebraicTopology.Support

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 880000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev AS (X : TopCat.{0}) := X.Sheaf Ab
private abbrev X := ambientTop
private abbrev O := ambientComplement
private abbrev E : X ≅ X := TopCat.isoOfHomeo ambientSignHomeomorphism
private abbrev P := TopCat.Sheaf.pushforward Ab E.hom
private abbrev V := rationalSheafForget X
private abbrev const := V.obj (constantRationalSheaf X)

local instance derived (X : TopCat.{0}) : HasDerivedCategory (AS X) := HasDerivedCategory.standard _
local instance P_additive : P.Additive where map_add := by intros; rfl
local instance P_equivalence : P.IsEquivalence :=
  (CategoryTheory.Equivalence.mk P (TopCat.Sheaf.pushforward Ab E.inv)
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) E.hom_inv_id.symm))
    (eqToIso (congrArg (TopCat.Sheaf.pushforward Ab) E.inv_hom_id))).isEquivalence_functor

private abbrev K (W : Opens X) : CochainComplex.Plus (AS X) := ⟨supportedInjectiveComplex X W, ⟨0, inferInstance⟩⟩
private abbrev Q := DerivedCategory.Plus.Q (C := AS X)
private abbrev H := DerivedCategory.Plus.homologyFunctor (AS X) 2
private abbrev T := (DerivedCategory.Plus.TStructure.t (C := AS X)).truncLE 5
private abbrev L := Q.obj (K O)
private abbrev J := T.obj L
private abbrev i := (DerivedCategory.Plus.TStructure.t (C := AS X)).truncLEι 5 |>.app L
private abbrev h := ambientDeck_preimage_complement
private abbrev c (W : Opens X) := (DerivedCategory.homologyFunctorFactors (AS X) 2).app (K W).obj
private abbrev χ := (derivedExactCohomologyNatIso P 2).hom
private abbrev N := supportedInjectiveComplex X O |>.homology (2 : ℤ)
private abbrev v := compactSupportedInjectiveOrientation

private theorem actualCochainDeck_homology :
    homologyMap compactSupportedInjectiveCochainDeck.hom 2 ≫ (((K O).obj.sc 2).mapHomologyIso P).hom =
      compactSupportedInjectiveDeck 2 := invariantOpenSupportedInjectiveDeck_cohomology E O h 2

private theorem actualDerivedDeck_homology :
    H.map compactAdditiveSupportedDeckIso.hom ≫ χ.app L ≫ P.map (c O).hom =
      (c O).hom ≫ compactSupportedInjectiveDeck 2 := by
  let a := compactSupportedInjectiveCochainDeck
  have hQ := derivedExplicitImage_cohomology P a 2
  change H.map (Q.map a ≫ P.rightDerivedFunctorPlusUnit.app (K O)) ≫ χ.app L ≫ P.map (c O).hom = _
  rw [hQ, actualCochainDeck_homology]

/-- The natural comparison between the support truncation's degree-two
sheaf and the untruncated supported injective resolution. -/
def compactSupportH2Iso : H.obj J ≅ N :=
  (@asIso _ _ _ _ (H.map i) (truncLEι_cohomology_isIso L 5 2 (by decide))) ≪≫ c O

/-- The conormal orientation is the positive complex orientation on the
actual compact supported truncation. -/
def compactSupportOrientation : const ⟶ H.obj J := v ≫ compactSupportH2Iso.inv

/-- Through the canonical comparison of support with its lower truncation,
the geometric deck action fixes the positive normal orientation. -/
theorem compactSupportOrientation_deck :
    compactSupportOrientation ≫ H.map (compactGeometricSupportTruncationDeck 5).hom ≫ χ.app J =
      V.map (constantSheafRestriction E.hom) ≫ P.map compactSupportOrientation := by
  let a := (compactGeometricSupportTruncationDeck 5).hom
  let b := compactAdditiveSupportedDeckIso.hom
  let p := compactSupportH2Iso
  let F := P.rightDerivedFunctorPlus
  have h₁ : a ≫ F.map i = i ≫ b := compactGeometricSupportTruncationDeck_square 5
  have h₂ : H.map (F.map i) ≫ χ.app L = χ.app J ≫ P.map (H.map i) := χ.naturality i
  have h₃ : H.map a ≫ χ.app J ≫ P.map p.hom = p.hom ≫ compactSupportedInjectiveDeck 2 := by
    change H.map a ≫ χ.app J ≫ P.map (H.map i ≫ (c O).hom) =
      (H.map i ≫ (c O).hom) ≫ compactSupportedInjectiveDeck 2
    rw [P.map_comp]
    calc
      _ = H.map a ≫ (χ.app J ≫ P.map (H.map i)) ≫ P.map (c O).hom := by simp only [Category.assoc]
      _ = H.map (a ≫ F.map i) ≫ χ.app L ≫ P.map (c O).hom := by
        rw [← h₂, H.map_comp]
        simp only [Category.assoc]
      _ = H.map i ≫ (H.map b ≫ χ.app L ≫ P.map (c O).hom) := by rw [h₁, H.map_comp]; simp only [Category.assoc]
      _ = _ := by rw [actualDerivedDeck_homology]; simp only [Category.assoc]
  have h₄ : v ≫ compactSupportedInjectiveDeck 2 = V.map (constantSheafRestriction E.hom) ≫ P.map v :=
    compactSupportedInjectiveOrientation_deck
  apply (cancel_mono (P.mapIso p).hom).mp
  change ((v ≫ p.inv) ≫ H.map a ≫ χ.app J) ≫ P.map p.hom =
    (V.map (constantSheafRestriction E.hom) ≫ P.map (v ≫ p.inv)) ≫ P.map p.hom
  have h₅ : P.map (v ≫ p.inv) ≫ P.map p.hom = P.map v := by
    rw [← P.map_comp, Category.assoc, p.inv_hom_id, Category.comp_id]
  calc
    _ = v ≫ p.inv ≫ (H.map a ≫ χ.app J ≫ P.map p.hom) := by simp only [Category.assoc]
    _ = v ≫ compactSupportedInjectiveDeck 2 := by rw [h₃, p.inv_hom_id_assoc]
    _ = _ := by rw [h₄, Category.assoc, h₅]

#print axioms actualDerivedDeck_homology
#print axioms compactSupportOrientation_deck

end

end MumfordUpstream.CubicSupportOrientationCohomology
