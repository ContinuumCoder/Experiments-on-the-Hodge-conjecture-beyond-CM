import MumfordUpstream.FamilyBettiPullback
import MumfordUpstream.CurveSurfaceBettiSheafComparison

/-! Degree-four family pullback in the same sheafified Betti model
that reads the Hilbert-surface coefficients. -/

namespace MumfordUpstream.FamilyBettiPullback

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open MumfordUpstream.CurveBettiCochainModel
open MumfordUpstream.CurveSurfaceSheafCohomology MumfordUpstream.CurveSurfaceDerivedPresheafModel
open OAI.Algebra.Homology.MapExtend.HomologicalComplex

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

private abbrev R := ModuleCat.{0} ℚ
private abbrev e := ComplexShape.embeddingUpNat
private abbrev C (S : TopCat.{0}) := RationalSheaves S

local instance (S : TopCat.{0}) : HasDerivedCategory (C S) := HasDerivedCategory.standard _
local instance (S : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology S) R := by
  have : PreservesFilteredColimitsOfSize.{0,0} (forget R) :=
    preservesFilteredColimitsOfSize_of_univLE.{0,0,0,0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

private abbrev Sh (S : TopCat.{0}) := presheafToSheaf (Opens.grothendieckTopology S) R
private abbrev F (S : TopCat.{0}) := (Sh S).mapHomologicalComplex (.up ℤ)
private abbrev H (S : TopCat.{0}) := DerivedCategory.Plus.homologyFunctor (C S) 4
private abbrev Hc (S : TopCat.{0}) := HomologicalComplex.homologyFunctor (C S) (.up ℤ) 4

local instance (S : TopCat.{0}) : (Sh S).Additive := Functor.additive_of_preserves_binary_products _
local instance (S : TopCat.{0}) : (Sh S).PreservesHomology := by
  let : PreservesFiniteLimits (Sh S) := inferInstanceAs (PreservesFiniteLimits
    (presheafToSheaf (Opens.grothendieckTopology S) R))
  let : PreservesFiniteColimits (Sh S) := inferInstanceAs (PreservesFiniteColimits
    (presheafToSheaf (Opens.grothendieckTopology S) R))
  infer_instance

private abbrev A {X S : TopCat.{0}} (f : X ⟶ S) := (bettiPresheafComplex f).extend e
private abbrev P {X S : TopCat.{0}} (f : X ⟶ S) := (bettiSheafComplex f).extend e
private def ψ {X S : TopCat.{0}} (f : X ⟶ S) : (F S).obj (A f) ≅ P f :=
  mapExtendCanonicalIso (Sh S) (bettiPresheafComplex f) e
private def mapCohomologyIso {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    (G : C ⥤ D) [G.Additive] [G.PreservesHomology] (K : CochainComplex C ℤ) :
    ((G.mapHomologicalComplex (.up ℤ)).obj K).homology 4 ≅ G.obj (K.homology 4) :=
  (K.sc 4).mapHomologyIso G

private theorem mapCohomologyIso_hom_naturality {C D : Type*}
    [Category C] [Category D] [Abelian C] [Abelian D]
    (G : C ⥤ D) [G.Additive] [G.PreservesHomology] {K L : CochainComplex C ℤ} (u : K ⟶ L) :
    homologyMap ((G.mapHomologicalComplex (.up ℤ)).map u) 4 ≫ (mapCohomologyIso G L).hom =
      (mapCohomologyIso G K).hom ≫ G.map (homologyMap u 4) :=
  ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ _ 4).map u) G

private abbrev hSh (S : TopCat.{0}) (K : CochainComplex (S.Presheaf R) ℤ) :=
  mapCohomologyIso (Sh S) K

variable {X Y S : TopCat.{0}} {f : X ⟶ S} {g : Y ⟶ S} (a : Y ⟶ X) (w : a ≫ f = g)
  [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  [LocallyPathConnectedSpace Y] [StronglyLocallyContractibleSpace Y] [MetrizableSpace Y]
  (I : InjectiveResolution (constantRationalSheaf X)) (J : InjectiveResolution (constantRationalSheaf Y))

private theorem familyDerivedPullback_homologyModel :
    (H S).map (familyDerivedPullback a w I J) ≫ (targetModelIso g J).hom =
      (targetModelIso f I).hom ≫ homologyMap (familyBettiPlusPullback a w).hom 4 := by
  let v := familyBettiPlusPullback a w
  let e₀ := (H S).mapIso (bettiDerivedImageIso f I)
  let e₁ := (H S).mapIso (bettiDerivedImageIso g J)
  let τ (L : CochainComplex.Plus (C S)) := (DerivedCategory.homologyFunctorFactors (C S) 4).app L.obj
  have hn : (H S).map ((DerivedCategory.Plus.Q (C := C S)).map v) ≫ (τ (bettiPlusComplex g)).hom =
      (τ (bettiPlusComplex f)).hom ≫ homologyMap v.hom 4 :=
    (DerivedCategory.homologyFunctorFactors (C S) 4).hom.naturality v.hom
  change (H S).map ((bettiDerivedImageIso f I).inv ≫
      (DerivedCategory.Plus.Q (C := C S)).map v ≫ (bettiDerivedImageIso g J).hom) ≫
      (e₁.inv ≫ (τ (bettiPlusComplex g)).hom) =
    (e₀.inv ≫ (τ (bettiPlusComplex f)).hom) ≫ homologyMap v.hom 4
  simp only [Functor.map_comp, Category.assoc]
  change e₀.inv ≫ (H S).map ((DerivedCategory.Plus.Q (C := C S)).map v) ≫
      e₁.hom ≫ e₁.inv ≫ (τ (bettiPlusComplex g)).hom = _
  rw [e₁.hom_inv_id_assoc]
  exact congrArg (e₀.inv ≫ ·) hn

/-- The actual coefficient map is the sheafification of degree-four
homology of the original maps on singular cochains of inverse images. -/
theorem familyDerivedPullback_presheafModel :
    (H S).map (familyDerivedPullback a w I J) ≫ (targetPresheafIso g J).hom =
      (targetPresheafIso f I).hom ≫
        (Sh S).map (homologyMap (extendMap (familyBettiPresheafPullback a w) e) 4) := by
  let M := extendMap (familyBettiPresheafPullback a w) e
  let N : P f ⟶ P g := (familyBettiPlusPullback a w).hom
  have hψ : (F S).map M ≫ (ψ g).hom = (ψ f).hom ≫ N :=
    mapExtendCanonicalIso_naturality (Sh S) (bettiPresheafComplex f) e (familyBettiPresheafPullback a w)
  have he : N ≫ (ψ g).inv = (ψ f).inv ≫ (F S).map M := by
    apply (cancel_mono (ψ g).hom).mp
    rw [Category.assoc, (ψ g).inv_hom_id, Category.comp_id,
      Category.assoc, hψ, (ψ f).inv_hom_id_assoc]
  have ht : (Hc S).map ((F S).map M) ≫ (hSh S (A g)).hom =
      (hSh S (A f)).hom ≫ (Sh S).map (homologyMap M 4) :=
    mapCohomologyIso_hom_naturality (Sh S) M
  have h := familyDerivedPullback_homologyModel a w I J
  change (H S).map (familyDerivedPullback a w I J) ≫
      ((targetModelIso g J).hom ≫ (Hc S).map (ψ g).inv ≫ (hSh S (A g)).hom) =
    ((targetModelIso f I).hom ≫ (Hc S).map (ψ f).inv ≫ (hSh S (A f)).hom) ≫
      (Sh S).map (homologyMap M 4)
  simp only [Category.assoc]
  rw [reassoc_of% h]
  change (targetModelIso f I).hom ≫ (Hc S).map N ≫ (Hc S).map (ψ g).inv ≫
      (hSh S (A g)).hom = _
  rw [← (Hc S).map_comp_assoc, he, Functor.map_comp, Category.assoc, ht]

#print axioms familyDerivedPullback_presheafModel

end

end MumfordUpstream.FamilyBettiPullback
