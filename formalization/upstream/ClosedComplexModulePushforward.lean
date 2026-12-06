import OAI.AlgebraicGeometry.Comparison.Betti.TopologicalSheafPullback
import OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.ClosedPushforwardExactness
import Mumford.DerivedOpenSupport
import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives

/-! A closed direct image preserves the hypercohomology of the
ordinary bounded-below complex. -/

namespace MumfordUpstream.ClosedComplexModulePushforward

open CategoryTheory Limits Opposite TopologicalSpace
open CategoryTheory.Functor
open TopCat.Presheaf
open OAI.AlgebraicGeometry.Comparison.Betti
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.ClosedPushforwardExactness.Constructions

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2900000

private abbrev Ab := ModuleCat.{0} ℂ
private abbrev Sh (X : TopCat.{0}) := Sheaf (Opens.grothendieckTopology X) Ab
private abbrev P {X Y : TopCat.{0}} (f : X ⟶ Y) : Sh X ⥤ Sh Y := TopCat.Sheaf.pushforward Ab f
private abbrev Γ₀ (X : TopCat.{0}) : Sh X ⥤ Ab := Sheaf.Γ (Opens.grothendieckTopology X) Ab

local instance : PreservesFilteredColimitsOfSize.{0,0} (forget Ab) :=
  preservesFilteredColimitsOfSize_of_univLE.{0,0,0,0} _
local instance (X : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology X) Ab :=
  HasSheafify.mk' _ _ (plusPlusAdjunction _ _)
local instance (X : TopCat.{0}) : HasDerivedCategory.{1} (Sh X) := HasDerivedCategory.standard _
local instance : HasDerivedCategory.{1} Ab := HasDerivedCategory.standard _
local instance (X : TopCat.{0}) : (Γ₀ X).Additive :=
  (constantSheafΓAdj (Opens.grothendieckTopology X) Ab).right_adjoint_additive
local instance {X Y : TopCat.{0}} (f : X ⟶ Y) : (P f).Additive where
  map_add := by intros; apply Sheaf.hom_ext; rfl

private abbrev stalk (X : TopCat.{0}) (x : X) := TopCat.Sheaf.forget Ab X ⋙ stalkFunctor Ab x

local instance (X : TopCat.{0}) (x : X) : (stalk X x).Additive :=
  Functor.additive_of_preserves_binary_products _

private theorem stalkClosedPushforward_natural {X Y : TopCat.{0}} (f : X ⟶ Y) (x : X)
    {F G : Sh X} (e : F ⟶ G) :
    ((P f ⋙ stalk Y (f x)).map e) ≫ stalkPushforward Ab f G.obj x =
      stalkPushforward Ab f F.obj x ≫ (stalk X x).map e := by
  change (stalkFunctor Ab (f x)).map ((pushforward Ab f).map e.hom) ≫ stalkPushforward Ab f G.obj x =
    stalkPushforward Ab f F.obj x ≫ (stalkFunctor Ab x).map e.hom
  apply stalk_hom_ext
  intro U hx
  rw [stalkFunctor_map_germ_assoc,stalkPushforward_germ,stalkPushforward_germ_assoc,
    stalkFunctor_map_germ,pushforward_map_app']

theorem closedComplexModulePushforward_preservesHomology {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hf : Topology.IsClosedEmbedding f) : (P f).PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro S hS
  apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mpr
  intro y
  by_cases hy : y ∈ Set.range f
  · obtain ⟨x,rfl⟩ := hy
    let e : P f ⋙ stalk Y (f x) ≅ stalk X x :=
      NatIso.ofComponents (fun A => @asIso _ _ _ _ (stalkPushforward Ab f A.obj x)
        (TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing Ab hf.isEmbedding.isInducing A.obj x))
        (fun {_ _} u => stalkClosedPushforward_natural f x u)
    let : (stalk X x).PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive _
    let : (P f ⋙ stalk Y (f x)).PreservesZeroMorphisms :=
      Functor.preservesZeroMorphisms_of_iso e.symm
    exact (ShortComplex.exact_iff_of_iso (S.mapNatIso e)).mpr
      ((TopCat.Sheaf.exact_iff_stalkFunctor_map_exact _).mp hS x)
  · exact ShortComplex.exact_of_isZero_X₂ _ (closedPushforwardSheaf_stalk_isZero f hf S.X₂ y hy)

private theorem closedPushforward_derivedUnit_isIso {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hf : Topology.IsClosedEmbedding f) (K : CochainComplex.Plus (Sh X)) :
    IsIso ((P f).rightDerivedFunctorPlusUnit.app K) := by
  obtain ⟨n,hn⟩ := K.property
  let : K.obj.IsStrictlyGE n := hn
  obtain ⟨I,_,i,hi⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  let J := (InjectiveObject.ι (Sh X)).mapCochainComplexPlus.obj I
  let : QuasiIso i.hom := hi
  let : (P f).PreservesHomology := closedComplexModulePushforward_preservesHomology f hf
  have hPi : CochainComplex.Plus.quasiIso (Sh Y) ((P f).mapCochainComplexPlus.map i) :=
    inferInstanceAs (QuasiIso (((P f).mapHomologicalComplex (.up ℤ)).map i.hom))
  let : IsIso (DerivedCategory.Plus.Q.map ((P f).mapCochainComplexPlus.map i)) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso (Sh Y)) _ hPi
  let : IsIso (DerivedCategory.Plus.Q.map i) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso (Sh X)) _ hi
  let : IsIso ((P f).rightDerivedFunctorPlusUnit.app J) := inferInstanceAs
    (IsIso ((P f).rightDerivedFunctorPlusUnit.app ((InjectiveObject.ι (Sh X)).mapCochainComplexPlus.obj I)))
  have h : IsIso (((P f).rightDerivedFunctorPlusUnit.app K) ≫
      (P f).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i)) := by
    have he := (P f).rightDerivedFunctorPlusUnit.naturality i
    change (DerivedCategory.Plus.Q.map ((P f).mapCochainComplexPlus.map i)) ≫
        (P f).rightDerivedFunctorPlusUnit.app J = (P f).rightDerivedFunctorPlusUnit.app K ≫
        (P f).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i) at he
    rw [← he]
    infer_instance
  let : IsIso (((P f).rightDerivedFunctorPlusUnit.app K) ≫
      (P f).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i)) := h
  exact IsIso.of_isIso_comp_right _ ((P f).rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map i))

private def topIso (X : TopCat.{0}) :
    Γ₀ X ≅ (sheafSections (Opens.grothendieckTopology X) Ab).obj (op ⊤) :=
  Sheaf.ΓNatIsoSheafSections _ _ isTerminalTop

private def closedModuleSectionsIso {X Y : TopCat.{0}} (f : X ⟶ Y) :
    P f ⋙ Γ₀ Y ≅ Γ₀ X :=
  Functor.isoWhiskerLeft (P f) (topIso Y) ≪≫ Iso.refl _ ≪≫ (topIso X).symm

def closedComplexModulePushforwardHypercohomologyIso {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hf : Topology.IsClosedEmbedding f) (K : CochainComplex.Plus (Sh X)) :
    (Γ₀ Y).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj ((P f).mapCochainComplexPlus.obj K)) ≅
      (Γ₀ X).rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj K) := by
  let F := P f ⋙ Γ₀ Y
  let G := Γ₀ X
  let : F.Additive := inferInstanceAs ((P f ⋙ Γ₀ Y).Additive)
  let : G.Additive := inferInstanceAs ((Γ₀ X).Additive)
  let : (P f).PreservesInjectiveObjects := TopologicalSheafPullback.sheafDirectImageInjectives f
  let : IsIso ((P f).rightDerivedFunctorPlusUnit.app K) := closedPushforward_derivedUnit_isIso f hf K
  let ι := CochainComplex.Plus.ι (Sh X)
  let e := F.mapCochainComplexPlusCompι ≪≫
    isoWhiskerLeft ι (NatIso.mapHomologicalComplex (closedModuleSectionsIso f) (.up ℤ)) ≪≫
    G.mapCochainComplexPlusCompι.symm
  let e' : F.mapCochainComplexPlus ≅ G.mapCochainComplexPlus :=
    ((CochainComplex.Plus.fullyFaithfulι Ab).whiskeringRight (CochainComplex.Plus (Sh X))).preimageIso e
  let eR : F.rightDerivedFunctorPlus ≅ G.rightDerivedFunctorPlus :=
    Functor.rightDerivedNatIso F.rightDerivedFunctorPlus G.rightDerivedFunctorPlus
      F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlusUnit
      (CochainComplex.Plus.quasiIso _) (isoWhiskerRight e' DerivedCategory.Plus.Q)
  exact (Γ₀ Y).rightDerivedFunctorPlus.mapIso (asIso ((P f).rightDerivedFunctorPlusUnit.app K)) ≪≫
    (Mumford.DerivedOpenSupport.derivedCompositionOfInjectives (P f) (Γ₀ Y)).symm.app _ ≪≫ eR.app _

#print axioms closedComplexModulePushforward_preservesHomology
#print axioms closedComplexModulePushforwardHypercohomologyIso

end
end MumfordUpstream.ClosedComplexModulePushforward
