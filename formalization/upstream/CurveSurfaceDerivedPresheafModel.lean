import MumfordUpstream.CurveSurfaceSheafCohomology
import MumfordUpstream.CurveSurfacePresheafComplex

/-! The actual derived degree-four coefficient map is sheafification of
the cohomology of the original shifted Betti presheaf map. -/

namespace MumfordUpstream.CurveSurfaceDerivedPresheafModel

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex
open Mumford.DeligneIntersectionComplex Mumford.CurveDerivedPushforward
open MumfordUpstream.CurveBettiCochainModel MumfordUpstream.CurveFamilyDerivedAction
open MumfordUpstream.CurveSurfaceSheafCohomology MumfordUpstream.CurveSurfacePresheafComplex
open MumfordUpstream.FiniteCoverCochainTrace
open OAI.Algebra.Homology.MapExtend.HomologicalComplex
open OAI.AlgebraicTopology.Cohomology.Singular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev R := ModuleCat.{0} ℚ
private abbrev K := Basic.singularCochains Q
private abbrev e := ComplexShape.embeddingUpNat
private abbrev k := (-4 : ℤ)
private abbrev S₀ (S : TopCat.{0}) := RationalSheaves S

local instance (S : TopCat.{0}) : HasDerivedCategory (S₀ S) := HasDerivedCategory.standard _
local instance (S : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology S) R := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget R) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

private abbrev Sh (S : TopCat.{0}) := presheafToSheaf (Opens.grothendieckTopology S) R
private abbrev ShZ (S : TopCat.{0}) := (Sh S).mapHomologicalComplex (.up ℤ)
private abbrev H (S : TopCat.{0}) := DerivedCategory.Plus.homologyFunctor (S₀ S) 4
private abbrev Hc (S : TopCat.{0}) := HomologicalComplex.homologyFunctor (S₀ S) (.up ℤ) 4
private abbrev I (S : TopCat.{0}) := CochainComplex.Plus.ι (S₀ S)

local instance (S : TopCat.{0}) : (Sh S).Additive := Functor.additive_of_preserves_binary_products _
local instance (S : TopCat.{0}) : (Sh S).PreservesHomology := by
  let : PreservesFiniteLimits (Sh S) := inferInstanceAs (PreservesFiniteLimits
    (presheafToSheaf (Opens.grothendieckTopology S) R))
  let : PreservesFiniteColimits (Sh S) := inferInstanceAs (PreservesFiniteColimits
    (presheafToSheaf (Opens.grothendieckTopology S) R))
  infer_instance

private def mapCohomologyIso {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology] (L : CochainComplex C ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj L).homology 4 ≅ F.obj (L.homology 4) :=
  (L.sc 4).mapHomologyIso F

private theorem mapCohomologyIso_hom_naturality {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology] {L M : CochainComplex C ℤ} (u : L ⟶ M) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map u) 4 ≫ (mapCohomologyIso F M).hom =
      (mapCohomologyIso F L).hom ≫ F.map (homologyMap u 4) :=
  ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ _ 4).map u) F

variable {X S : TopCat.{0}} (f : X ⟶ S)
  [LocallyPathConnectedSpace X] [StronglyLocallyContractibleSpace X] [MetrizableSpace X]
  (J : InjectiveResolution (constantRationalSheaf X))

private abbrev A {C : TopCat.{0}} (f : C ⟶ S) := (bettiPresheafComplex f).extend e
private abbrev B {C : TopCat.{0}} (f : C ⟶ S) := (bettiSheafComplex f).extend e
private def ψ {C : TopCat.{0}} (f : C ⟶ S) : (ShZ S).obj (A f) ≅ B f :=
  mapExtendCanonicalIso (Sh S) (bettiPresheafComplex f) e
private def ψs {C : TopCat.{0}} (f : C ⟶ S) : (ShZ S).obj ((A f)⟦k⟧) ≅ (B f)⟦k⟧ :=
  ((ShZ S).commShiftIso k).app (A f) ≪≫ (shiftFunctor _ k).mapIso (ψ f)

/-- The actual target higher direct image, expressed as sheafification
of the cohomology of the extended Betti presheaf complex. -/
def targetPresheafIso : (H S).obj (directImageConstant f) ≅ (Sh S).obj ((A f).homology 4) :=
  targetModelIso f J ≪≫ (Hc S).mapIso (ψ f).symm ≪≫ mapCohomologyIso (Sh S) (A f)

/-- The actual shifted source with the same presheaf comparison. -/
def sourcePresheafIso : (H S).obj ((directImageConstant f)⟦k⟧) ≅
    (Sh S).obj (((A f)⟦k⟧).homology 4) :=
  sourceModelIso f J ≪≫ (Hc S).mapIso (ψs f).symm ≪≫ mapCohomologyIso (Sh S) ((A f)⟦k⟧)

variable {E C : TopCat.{0}} {p : E ⟶ X} (P : FiniteCover p)
  (q : E ⟶ C) (g : C ⟶ S) (h : q ≫ g = p ≫ f)
  (γ : (K E).X 4) (hγ : (K E).d 4 5 γ = 0)
  [LocallyPathConnectedSpace C] [StronglyLocallyContractibleSpace C] [MetrizableSpace C]
  (J₀ : InjectiveResolution (constantRationalSheaf C))

/-- Sheafification of the ordinary presheaf complex map computes the
actual degree-four coefficient arrow used in the Leray correction. -/
theorem actionDerived_presheafModel :
    (H S).map (actionDerived P f q g h γ hγ J₀ J) ≫ (targetPresheafIso f J).hom =
      (sourcePresheafIso g J₀).hom ≫ (Sh S).map (homologyMap (presheafShiftedAction P f q g h γ hγ) 4) := by
  let d := actionDerived P f q g h γ hγ J₀ J
  let M := presheafShiftedAction P f q g h γ hγ
  let N := sheafShiftedAction P f q g h γ hγ
  let F := ShZ S
  let H₀ := Hc S
  let u := mapCohomologyIso (Sh S) (A f)
  let v := mapCohomologyIso (Sh S) ((A g)⟦k⟧)
  have hn : (H S).map d ≫ (targetModelIso f J).hom =
      (sourceModelIso g J₀).hom ≫ H₀.map N := actionDerived_homologyModel f J P q g h γ hγ J₀
  have hψ : F.map M ≫ (ψ f).hom = (ψs g).hom ≫ N := by
    let i := ((ShZ S).commShiftIso k).app (A g)
    let j := (shiftFunctor _ k).mapIso (ψ g)
    have hh : F.map M ≫ (ψ f).hom = i.hom ≫ j.hom ≫ N :=
      sheafify_presheafShiftedAction P f q g h γ hγ
    exact hh.trans (Category.assoc _ _ _).symm
  have he : N ≫ (ψ f).inv = (ψs g).inv ≫ F.map M := by
    rw [← cancel_mono (ψ f).hom, Category.assoc, (ψ f).inv_hom_id, Category.comp_id,
      Category.assoc, hψ, (ψs g).inv_hom_id_assoc]
  have ht : H₀.map (F.map M) ≫ u.hom = v.hom ≫ (Sh S).map (homologyMap M 4) :=
    mapCohomologyIso_hom_naturality (Sh S) M
  change (H S).map d ≫ ((targetModelIso f J).hom ≫ H₀.map (ψ f).inv ≫ u.hom) =
    ((sourceModelIso g J₀).hom ≫ H₀.map (ψs g).inv ≫ v.hom) ≫ (Sh S).map (homologyMap M 4)
  simp only [Category.assoc]
  rw [reassoc_of% hn, ← H₀.map_comp_assoc, he, H₀.map_comp, Category.assoc, ht]

#print axioms actionDerived_presheafModel

end
end MumfordUpstream.CurveSurfaceDerivedPresheafModel
