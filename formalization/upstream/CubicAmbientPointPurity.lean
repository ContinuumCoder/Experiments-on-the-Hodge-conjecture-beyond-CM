import MumfordUpstream.CubicAmbientFinitePointPurity
import MumfordUpstream.CubicInjectiveSupport
import MumfordUpstream.CubicIntersectionBoundary
import OAI.AlgebraicTopology.Support.NestedLocalization

/-! # Point support in the ambient projective bundle -/

namespace MumfordUpstream.CubicAmbientPointPurity

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Set Topology
open Mumford.Cubic
open MumfordUpstream.CubicAmbientTopology MumfordUpstream.CubicAmbientSeparation
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicRelativePurity
open MumfordUpstream.LocalSupportInjective MumfordUpstream.RelativeCohomologyComparison
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.NormalPairRecenter
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeOpenSupport
open OAI.AlgebraicTopology.Support
open OAI.AlgebraicTopology.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private abbrev Ab := AddCommGrpCat.{0}
private abbrev UQ : ModuleCat.{0} ℚ ⥤ Ab := forget₂ _ _
private abbrev I := SingularFlasqueModel.Singular.rationalConstantInjectiveComplex ambientTop

local instance ambientPointSupportAdditive (U : Opens ambientTop) :
    (DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside ambientTop U).Additive where
  map_add := by
    intro F G f g
    apply (cancel_mono (kernel.ι _)).1
    rw [Preadditive.add_comp]
    simp [DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside,Preadditive.comp_add]

private abbrev supported (U : Opens ambientTop) :=
  ((DerivedSections.TopCat.Sheaf.sheafSectionsSupportedOutside ambientTop U).mapHomologicalComplex (.up ℤ)).obj I

/-- Finite point supports in a smooth complex fivefold have no cohomology sheaves
outside real normal degree ten. The proof tests actual neighborhoods of every point. -/
theorem ambientFiniteSupportCohomologySheaf_isZero (S : Set ambientTop) (hS : S.Finite)
    (n : ℕ) (hn : n ≠ 10) : IsZero ((supported (finiteSupportComplement S hS)).homology (n : ℤ)) := by
  let U := finiteSupportComplement S hS
  let K := supported U
  apply (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).mpr
  intro x
  by_cases hx : x ∈ S
  · let F := TopCat.Sheaf.forget Ab ambientTop ⋙ TopCat.Presheaf.stalkFunctor Ab x
    let e := @injectiveSupportCohomologySheafIsoRelative ambientTop compactAmbient_t2Space
      compactAmbient_open_paracompact compactAmbient_contractibleOpenBasis S (finiteSupportClosed S hS) n
    let f := F.mapIso e ≪≫ supportRelativeStalkIso ambientTop S n x
    exact f.isZero_iff.mpr (UQ.map_isZero (compactAmbientRelativeFiniteSupportStalk_isZero S hS ⟨x, hx⟩ n hn))
  · apply CohomologyStalkIs.TopCat.cohomologySheaf_stalk_isZero_of_cofinal_sections ambientTop K (n : ℤ) x
    intro W hxW
    let V := U ⊓ W
    refine ⟨V, inf_le_right, ⟨hx, hxW⟩, ?_⟩
    let : (DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation ambientTop V).Additive :=
      ⟨by intros; rfl⟩
    let S := (((DerivedSectionsLocalization.TopCat.Sheaf.supportEvaluation ambientTop V).mapHomologicalComplex
      (.up ℤ)).obj K).sc (n : ℤ)
    exact S.isZero_homology_of_isZero_X₂
      (SectionRestrictionIs.TopCat.Sheaf.supportedOutsideSections_isZero_of_le ambientTop U V (I.X (n : ℤ)) inf_le_left)

private abbrev nestedSupport {U V : Opens ambientTop} (h : V ≤ U) :=
  NestedLocalization.TopCat.Sheaf.nestedSupportRestrictionComplexShortComplex ambientTop h I

private theorem nestedSupportShortExact {U V : Opens ambientTop} (h : V ≤ U) : (nestedSupport h).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  let F := I.X n
  let : Injective (I.X n) :=
    SingularFlasqueModel.Singular.rationalConstantInjectiveComplex_injective ambientTop n
  change (NestedLocalization.TopCat.Sheaf.nestedSupportRestrictionShortComplex ambientTop h F).ShortExact
  rw [NestedLocalization.TopCat.Sheaf.nestedSupportRestrictionShortComplex_eq]
  let : F.IsFlasque := InjectiveFlasque.TopCat.injective_isFlasque ambientTop (I.X n)
  let : Epi ((DerivedSections.TopCat.Sheaf.toOpenRestrictionPushforward ambientTop U).app F) :=
    DerivedSectionsLocalization.TopCat.Sheaf.toOpenRestrictionPushforward_epi ambientTop U F
  exact OAI.CategoryTheory.Abelian.KernelCompositionShortExact.kernelFactorizationShortComplex_shortExact _ _ _ _

/-- Removing a finite subset from a closed support does not change any cohomology
sheaf in degrees whose two adjacent finite-point cohomology sheaves vanish. -/
def finiteSupportRemovalCohomologyIso (S : Set ambientTop) (hS : S.Finite) (V : Opens ambientTop)
    (h : V ≤ finiteSupportComplement S hS) (n : ℕ) (hn : n < 9) :
    (nestedSupport h).X₂.homology (n : ℤ) ≅ (nestedSupport h).X₃.homology (n : ℤ) := by
  let K := nestedSupport h
  let E := nestedSupportShortExact h
  let f := HomologicalComplex.homologyMap K.g (n : ℤ)
  have h₀ : IsZero (K.X₁.homology (n : ℤ)) := ambientFiniteSupportCohomologySheaf_isZero S hS n (by omega)
  have h₁ : IsZero (K.X₁.homology ((n : ℤ) + 1)) := by
    exact_mod_cast ambientFiniteSupportCohomologySheaf_isZero S hS (n + 1) (by omega)
  have : Mono f := (E.homology_exact₂ (n : ℤ)).mono_g (h₀.eq_of_src _ _)
  have : Epi f := (E.homology_exact₃ (n : ℤ) ((n : ℤ) + 1) (by simp)).epi_f (h₁.eq_of_tgt _ _)
  have := isIso_of_mono_of_epi f
  exact asIso f

theorem finiteSupportRemovalCohomologyIso_hom (S : Set ambientTop) (hS : S.Finite) (V : Opens ambientTop)
    (h : V ≤ finiteSupportComplement S hS) (n : ℕ) (hn : n < 9) :
    (finiteSupportRemovalCohomologyIso S hS V h n hn).hom =
      HomologicalComplex.homologyMap (nestedSupport h).g (n : ℤ) := rfl

#print axioms ambientFiniteSupportCohomologySheaf_isZero
#print axioms finiteSupportRemovalCohomologyIso

end

end MumfordUpstream.CubicAmbientPointPurity
