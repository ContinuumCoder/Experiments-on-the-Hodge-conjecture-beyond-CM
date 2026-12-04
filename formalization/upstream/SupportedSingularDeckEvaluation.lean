import MumfordUpstream.SingularResolutionDeck
import MumfordUpstream.SupportedSingularBettiPullback

/-! # Normalization of the sheaf-level geometric supported deck pullback -/

namespace MumfordUpstream.SupportedSingularDeckEvaluation

open CategoryTheory CategoryTheory.Limits TopologicalSpace HomologicalComplex
open OAI.AlgebraicTopology.Singular OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open MumfordUpstream.SingularResolutionDeck MumfordUpstream.SupportPushforwardNaturality

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab
private abbrev Z := ComplexShape.embeddingUpNat
private abbrev C (X : TopCat.{0}) := SheafCochain.singularCochainSheafComplex ℚ X
private abbrev E (X : TopCat.{0}) := (C X).extend Z

local instance pushforwardAdditive {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward Ab f).Additive where
  map_add := by intros; rfl

variable {X Y : TopCat.{0}} (e : X ≅ Y) (V : Opens Y)

private abbrev P := TopCat.Sheaf.pushforward Ab e.hom
private abbrev c := SheafCochainRestriction.singularRestrictionSheafComplex ℚ e.hom
private abbrev U := (Opens.map e.hom).obj V
private abbrev sy := sheafSectionsSupportedOutside Y V
private abbrev sx := sheafSectionsSupportedOutside X (U e V)
private abbrev ay := (sheafSectionsSupportedOutsideInclusion Y V).mapHomologicalComplex (.up ℤ)
private abbrev ax := (sheafSectionsSupportedOutsideInclusion X (U e V)).mapHomologicalComplex (.up ℤ)

/-- The original geometric singular-cochain pullback, in integer degrees. -/
def extendedGeometricSingularPullback : E Y ⟶ ((P e).mapHomologicalComplex (.up ℤ)).obj (E X) :=
  extendMap (c e) Z ≫ (mapExtendCanonicalIso (P e) (C X) Z).inv

private theorem supportPushforwardComplexIso_inclusion :
    ((NatIso.mapHomologicalComplex (supportPushforwardNatIso e.hom V) (.up ℤ)).app (E X)).hom ≫
        ((P e).mapHomologicalComplex (.up ℤ)).map ((ax e V).app (E X)) =
      (ay V).app (((P e).mapHomologicalComplex (.up ℤ)).obj (E X)) := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact supportPushforwardIso_inclusion e.hom V ((E X).X n)

/-- The supported pullback on the actual singular model is normalized by its
inclusion into the original absolute singular cochain complex. -/
theorem supportedSingularDeckPullback_inclusion :
    (supportedSingularDeckPullback e V).hom ≫
        ((P e).mapHomologicalComplex (.up ℤ)).map ((ax e V).app (E X)) =
      (ay V).app (E Y) ≫ extendedGeometricSingularPullback e := by
  let s := (sy V).mapHomologicalComplex (.up ℤ)
  let r := ((NatIso.mapHomologicalComplex (supportPushforwardNatIso e.hom V) (.up ℤ)).app (E X)).hom
  let a := extendedGeometricSingularPullback e
  let t := extendMap (c e) Z
  let h := (mapExtendCanonicalIso (P e) (C X) Z).inv
  let j := ((P e).mapHomologicalComplex (.up ℤ)).map ((ax e V).app (E X))
  change (s.map t ≫ (s.map h ≫ r)) ≫ j = (ay V).app (E Y) ≫ a
  have hr : r ≫ j = (ay V).app (((P e).mapHomologicalComplex (.up ℤ)).obj (E X)) :=
    supportPushforwardComplexIso_inclusion e V
  have hn : s.map a ≫ (ay V).app (((P e).mapHomologicalComplex (.up ℤ)).obj (E X)) =
      (ay V).app (E Y) ≫ a := (ay V).naturality a
  calc
    _ = s.map t ≫ s.map h ≫ (r ≫ j) := by simp only [Category.assoc]
    _ = s.map a ≫ (r ≫ j) := (s.map_comp_assoc t h _).symm
    _ = _ := (congrArg (s.map a ≫ ·) hr).trans hn

#print axioms supportedSingularDeckPullback_inclusion

end

end MumfordUpstream.SupportedSingularDeckEvaluation
