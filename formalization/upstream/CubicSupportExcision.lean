import MumfordUpstream.CubicAmbientPointPurity
import MumfordUpstream.CubicRegularAmbient
import MumfordUpstream.SupportedDerivedRestriction

/-! # The additive support complex through degree five after point excision -/

namespace MumfordUpstream.CubicSupportExcision

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAmbientPointPurity
open MumfordUpstream.CubicRegularAmbient MumfordUpstream.SupportedDerivedRestriction
open OAI.AlgebraicTopology.Sheaf
open OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf
open OAI.AlgebraicTopology.Support.NestedLocalization.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev Ab := AddCommGrpCat.{0}
private abbrev ASh (X : TopCat.{0}) := X.Sheaf Ab
local instance ambientHasDerived (X : TopCat.{0}) : HasDerivedCategory (ASh X) := HasDerivedCategory.standard _

/-- The inclusion of a lower truncation is an isomorphism in degrees at or below its bound. -/
theorem truncLEι_cohomology_isIso {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    (K : DerivedCategory.Plus C) (a n : ℤ) (hn : n ≤ a) :
    IsIso ((DerivedCategory.Plus.homologyFunctor C n).map ((DerivedCategory.Plus.TStructure.t.truncLEι a).app K)) := by
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  let T := (t.triangleLEGT a).obj K
  let hT := t.triangleLEGT_distinguished a K
  let H := DerivedCategory.Plus.homologyFunctor C
  let L := (t.truncGT a).obj K
  have hL : L.IsGE (a + 1) := inferInstance
  have h₀ : IsZero ((H n).obj L) := DerivedCategory.Plus.isZero_homology_of_isGE L (a + 1) n (by omega)
  have h₁ : IsZero ((H (n - 1)).obj L) := DerivedCategory.Plus.isZero_homology_of_isGE L (a + 1) _ (by omega)
  let E := (H 0).homologySequence_exact₁ T hT (n - 1) n (by omega)
  have : Mono ((H n).map T.mor₁) := E.mono_g (h₁.eq_zero_of_src _)
  have : Epi ((H n).map T.mor₁) := ((H n).map_distinguished_exact T hT).epi_f (h₀.eq_zero_of_tgt _)
  exact isIso_of_mono_of_epi ((H n).map T.mor₁)

private theorem truncLE_map_isIso_of_cohomology {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) (a : ℤ)
    (hf : ∀ n ≤ a, IsIso ((DerivedCategory.Plus.homologyFunctor C n).map f)) :
    IsIso ((DerivedCategory.Plus.TStructure.t.truncLE a).map f) := by
  apply (DerivedCategory.Plus.isIso_iff _).2
  intro n
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  let H := DerivedCategory.Plus.homologyFunctor C n
  by_cases hn : n ≤ a
  · let p := (t.truncLEι a).app K
    let q := (t.truncLEι a).app L
    let g := (t.truncLE a).map f
    have he : H.map g ≫ H.map q = H.map p ≫ H.map f := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg H.map ((t.truncLEι a).naturality f)
    have : IsIso (H.map p) := truncLEι_cohomology_isIso K a n hn
    have : IsIso (H.map q) := truncLEι_cohomology_isIso L a n hn
    have : IsIso (H.map f) := hf n hn
    have : IsIso (H.map g ≫ H.map q) := he ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ (H.map q)
  · have hz (A : DerivedCategory.Plus C) : IsZero (H.obj ((t.truncLE a).obj A)) :=
      DerivedCategory.Plus.isZero_homology_of_isLE ((t.truncLE a).obj A) a n (by omega)
    let e := (hz K).iso (hz L)
    have he : H.map ((t.truncLE a).map f) = e.hom := (hz K).eq_of_src _ _
    change IsIso (H.map ((t.truncLE a).map f))
    rw [he]
    infer_instance

private abbrev A := ambientTop
private abbrev I := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex A
private abbrev K : CochainComplex.Plus (ASh A) := ⟨I, ⟨0, inferInstance⟩⟩
private abbrev pS (V : Opens A) : CochainComplex.Plus (ASh A) :=
  (sheafSectionsSupportedOutside A V).mapCochainComplexPlus.obj K
private abbrev pT {V U : Opens A} (hVU : V ≤ U) : CochainComplex.Plus (ASh A) :=
  (sheafSectionsBetweenOpens A hVU).mapCochainComplexPlus.obj K
private abbrev r {V U : Opens A} (hVU : V ≤ U) : pS V ⟶ pT hVU :=
  ⟨(nestedSupportRestrictionComplexShortComplex A hVU I).g⟩
private abbrev q := DerivedCategory.Plus.Q (C := ASh A)

private theorem pointRestrictionTruncLE_isIso (points : Set A) (hpoints : points.Finite) (V : Opens A)
    (hVU : V ≤ finiteSupportComplement points hpoints) :
    IsIso ((DerivedCategory.Plus.TStructure.t.truncLE 5).map (q.map (r hVU))) := by
  apply truncLE_map_isIso_of_cohomology
  intro n hn
  let S := nestedSupportRestrictionComplexShortComplex A hVU I
  let H := DerivedCategory.Plus.homologyFunctor (ASh A) n
  by_cases h0 : 0 ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hm : m < 9 := by omega
    have hR : IsIso (HomologicalComplex.homologyMap S.g (m : ℤ)) := by
      rw [← finiteSupportRemovalCohomologyIso_hom points hpoints V hVU m hm]
      exact (finiteSupportRemovalCohomologyIso points hpoints V hVU m hm).isIso_hom
    let E := DerivedCategory.homologyFunctorFactors (ASh A) (m : ℤ)
    have hN : H.map (q.map (r hVU)) ≫ E.hom.app S.X₃ = E.hom.app S.X₂ ≫ HomologicalComplex.homologyMap S.g (m : ℤ) :=
      E.hom.naturality S.g
    have : IsIso (H.map (q.map (r hVU)) ≫ E.hom.app S.X₃) := by rw [hN]; infer_instance
    exact IsIso.of_isIso_comp_right _ (E.hom.app S.X₃)
  · have hK (L : CochainComplex.Plus (ASh A)) [L.obj.IsStrictlyGE 0] : IsZero (H.obj (q.obj L)) := by
      let e := (DerivedCategory.homologyFunctorFactors (ASh A) n).app L.obj
      exact e.isZero_iff.mpr (L.obj.isZero_of_isGE 0 n (by omega))
    have h₂ : (pS V).obj.IsStrictlyGE 0 := by
      change CochainComplex.IsStrictlyGE (((sheafSectionsSupportedOutside A V).mapHomologicalComplex (.up ℤ)).obj I) 0
      infer_instance
    have h₃ : (pT hVU).obj.IsStrictlyGE 0 := by
      change CochainComplex.IsStrictlyGE (((sheafSectionsBetweenOpens A hVU).mapHomologicalComplex (.up ℤ)).obj I) 0
      infer_instance
    let e := (hK (pS V)).iso (hK (pT hVU))
    have he : H.map (q.map (r hVU)) = e.hom := (hK (pS V)).eq_of_src _ _
    change IsIso (H.map (q.map (r hVU)))
    rw [he]
    infer_instance

local instance openPushforward_additive (U : Opens A) : (TopCat.Sheaf.pushforward Ab U.inclusion').Additive where
  map_add := by intros; rfl
local instance openPullback_additive (U : Opens A) : (U.isOpenEmbedding.sheafPullback Ab).Additive :=
  OpenRestriction.TopCat.openSheafRestriction_additive A U

/-- Removing a finite subset of the closed support preserves its ambient
supported complex below the degree-six boundary. -/
def finiteSupportExcisionIso (points : Set A) (hpoints : points.Finite) (V : Opens A)
    (hVU : V ≤ finiteSupportComplement points hpoints) :
    let U := finiteSupportComplement points hpoints
    (DerivedCategory.Plus.TStructure.t.truncLE 5).obj (q.obj (pS V)) ≅
      (DerivedCategory.Plus.TStructure.t.truncLE 5).obj ((TopCat.Sheaf.pushforward Ab U.inclusion').rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj ((sheafSectionsSupportedOutside A V ⋙ U.isOpenEmbedding.sheafPullback Ab).mapCochainComplexPlus.obj K))) := by
  dsimp only
  let t := DerivedCategory.Plus.TStructure.t (C := ASh A)
  let e := supportedRestrictionDerivedIso A hVU K 0 (fun n => InjectiveFlasque.TopCat.injective_isFlasque A (I.X n))
  exact (@asIso _ _ _ _ ((t.truncLE 5).map (q.map (r hVU))) (pointRestrictionTruncLE_isIso points hpoints V hVU)) ≪≫
    (t.truncLE 5).mapIso e

/-- Finite support excision for the compact witness. -/
def compactCubicSupportExcisionIso :
    let U := ambientRegularOpen
    let V := ambientComplement
    (DerivedCategory.Plus.TStructure.t.truncLE 5).obj (q.obj (pS V)) ≅
      (DerivedCategory.Plus.TStructure.t.truncLE 5).obj ((TopCat.Sheaf.pushforward Ab U.inclusion').rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj ((sheafSectionsSupportedOutside A V ⋙ U.isOpenEmbedding.sheafPullback Ab).mapCochainComplexPlus.obj K))) :=
  finiteSupportExcisionIso ambientCubicSingularPoints ambientCubicSingularPoints_finite
    ambientComplement ambientComplement_le_regularOpen

#print axioms compactCubicSupportExcisionIso
#print axioms finiteSupportExcisionIso

end

end MumfordUpstream.CubicSupportExcision
