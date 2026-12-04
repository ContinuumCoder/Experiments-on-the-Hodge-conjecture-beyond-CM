import Mumford.CurveLerayShift
import Mathlib.Topology.Sheaves.LocallySurjective

/-!
# Derived orientation from ordinary purity on a closed support

Direct image on rational sheaves is exact for an actual closed embedding.
Consequently purity of the supported complex and an orientation of its
sole nonzero cohomology sheaf recover the derived orientation needed
for the degree-shifted Leray map.
-/

namespace Mumford.ClosedSupportOrientation

open CategoryTheory Limits Opposite TopologicalSpace
open Mumford.DeligneIntersectionComplex Mumford.DerivedOpenSupport Mumford.CurveDerivedPushforward

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private abbrev Coeff := ModuleCat.{0} ℚ

local instance (X : TopCat.{0}) : HasSheafify (Opens.grothendieckTopology X) Coeff := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget Coeff) :=
    preservesFilteredColimitsOfSize_of_univLE.{0, 0, 0, 0} _
  exact HasSheafify.mk' _ _ (plusPlusAdjunction _ _)

local instance (X : TopCat.{0}) : HasDerivedCategory (RationalSheaves X) := HasDerivedCategory.standard _

local instance {E X : TopCat.{0}} (i : E ⟶ X) : (rationalSheafPushforward i).Additive where
  map_add := by
    intros
    apply Sheaf.hom_ext
    rfl

private theorem preimageOpens_surjective {E X : TopCat.{0}} (i : E ⟶ X) (hi : Topology.IsInducing i) :
    Function.Surjective (Opens.map i).obj := by
  intro W
  obtain ⟨V, hV, hEq⟩ := hi.isOpen_iff.mp W.isOpen
  exact ⟨⟨V, hV⟩, Opens.ext hEq⟩

/-- Direct image by an actual closed embedding preserves epimorphisms of
rational sheaves. -/
theorem closedPushforward_preservesEpimorphisms {E X : TopCat.{0}} (i : E ⟶ X)
    (hi : Topology.IsClosedEmbedding i) : (rationalSheafPushforward i).PreservesEpimorphisms := by
  constructor
  intro F G u hu
  let P := rationalSheafPushforward i
  let B := Opens.map i
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi (P.map u)).mp
  apply (TopCat.Presheaf.isLocallySurjective_iff (P.map u).hom).mpr
  intro V s x hxV
  by_cases hx : x ∈ Set.range i
  · obtain ⟨y, rfl⟩ := hx
    have hu' := (TopCat.Sheaf.isLocallySurjective_iff_epi u).mpr hu
    obtain ⟨W, hW, ⟨b, hb⟩, hyW⟩ := (TopCat.Presheaf.isLocallySurjective_iff u.hom).mp hu'
      (B.obj V) s y hxV
    obtain ⟨L, hL⟩ := preimageOpens_surjective i hi.isInducing W
    let T := L ⊓ V
    have hT : B.obj T = W := by
      change B.obj L ⊓ B.obj V = W
      rw [hL, inf_eq_left.mpr hW]
    have hyT : i y ∈ T := ⟨show y ∈ B.obj L from hL.symm ▸ hyW, hxV⟩
    clear hL
    subst W
    exact ⟨T, inf_le_right, ⟨b, hb⟩, hyT⟩
  · let L : Opens X := ⟨(Set.range i)ᶜ, hi.isClosed_range.isOpen_compl⟩
    let T := L ⊓ V
    have hT : i ⁻¹' (T : Set X) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hy.1 ⟨y, rfl⟩
    refine ⟨T, inf_le_right, ⟨0, ?_⟩, ⟨hx, hxV⟩⟩
    apply TopCat.Presheaf.section_ext G
    intro y hy
    have hy' : y ∈ (∅ : Set E) := hT ▸ (show y ∈ i ⁻¹' (T : Set X) from hy)
    exact hy'.elim

private theorem closedPushforward_preservesFiniteColimits {E X : TopCat.{0}} (i : E ⟶ X)
    (hi : Topology.IsClosedEmbedding i) : PreservesFiniteColimits (rationalSheafPushforward i) := by
  let F := rationalSheafPushforward i
  let : F.PreservesEpimorphisms := closedPushforward_preservesEpimorphisms i hi
  let : F.IsRightAdjoint := (TopCat.Sheaf.pullbackPushforwardAdjunction Coeff i).isRightAdjoint
  let : F.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels F
  exact Functor.preservesFiniteColimits_of_preservesHomology F

private def closedConstantPushforwardIso {E X : TopCat.{0}} (i : E ⟶ X) (hi : Topology.IsClosedEmbedding i) :
    (derivedRationalPushforward i).obj (constantRationalComplex E) ≅
      (DerivedCategory.Plus.singleFunctor (RationalSheaves X) 0).obj
        ((rationalSheafPushforward i).obj (constantRationalSheaf E)) := by
  let F := rationalSheafPushforward i
  let A := constantRationalSheaf E
  let : F.IsRightAdjoint := (TopCat.Sheaf.pullbackPushforwardAdjunction Coeff i).isRightAdjoint
  let : PreservesFiniteColimits F := closedPushforward_preservesFiniteColimits i hi
  let K : CochainComplex.Plus (RationalSheaves E) :=
    ⟨(CochainComplex.singleFunctor _ 0).obj A, ⟨0, inferInstance⟩⟩
  let L : CochainComplex.Plus (RationalSheaves X) :=
    ⟨(CochainComplex.singleFunctor _ 0).obj (F.obj A), ⟨0, inferInstance⟩⟩
  let h : IsIso (F.rightDerivedFunctorPlusUnit.app K) := isIso_rightDerivedUnit_of_exact F K
  let e : F.mapCochainComplexPlus.obj K ≅ L :=
    (CochainComplex.Plus.fullyFaithfulι _).preimageIso
      ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).app A)
  exact (asIso (F.rightDerivedFunctorPlusUnit.app K)).symm ≪≫ DerivedCategory.Plus.Q.mapIso e

/-- Purity and an orientation of the genuine degree-(r) support sheaf
give a derived isomorphism from the shifted constant sheaf of the closed
support. -/
def nativeDerivedOrientation {E X U : TopCat.{0}} (i : E ⟶ X) (hi : Topology.IsClosedEmbedding i)
    (j : U ⟶ X) (r : ℤ)
    [(rationalSupportSheafComplex j).IsGE r] [(rationalSupportSheafComplex j).IsLE r]
    (e : (rationalSheafPushforward i).obj (constantRationalSheaf E) ≅
      (DerivedCategory.Plus.homologyFunctor (RationalSheaves X) r).obj (rationalSupportSheafComplex j)) :
    ((derivedRationalPushforward i).obj (constantRationalComplex E))⟦-r⟧ ≅ rationalSupportSheafComplex j :=
  ((shiftFunctor _ (-r)).mapIso (closedConstantPushforwardIso i hi)) ≪≫
    ((DerivedCategory.Plus.singleFunctors (RationalSheaves X)).shiftIso (-r) r 0 (by omega)).app _ ≪≫
    (DerivedCategory.Plus.singleFunctor (RationalSheaves X) r).mapIso e ≪≫
    (singleDegreeIso (rationalSupportSheafComplex j) r).symm

#print axioms closedPushforward_preservesEpimorphisms
#print axioms nativeDerivedOrientation

end

end Mumford.ClosedSupportOrientation
