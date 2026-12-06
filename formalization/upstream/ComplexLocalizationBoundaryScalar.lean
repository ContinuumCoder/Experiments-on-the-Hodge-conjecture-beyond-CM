import MumfordUpstream.ComplexInjectiveCoefficientScalar

/-! The boundary of the actual ambient support sequence is compatible
with the scalar lifted to its injective resolution. -/

namespace MumfordUpstream.ComplexSupportInjective

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TopologicalSpace HomologicalComplex
open OAI.AlgebraicTopology.Support.DerivedSections.TopCat.Sheaf

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

private abbrev Ab := AddCommGrpCat.{0}
private abbrev A (X : TopCat.{0}) := X.Sheaf Ab
local instance boundaryScalarDerived (X : TopCat.{0}) : HasDerivedCategory (A X) := HasDerivedCategory.standard _
private abbrev Q (X : TopCat.{0}) := DerivedCategory.Plus.Q (C := A X)
private abbrev R (X : TopCat.{0}) (U : Opens X) := openRestrictionPushforward X U
private abbrev P (X : TopCat.{0}) (U : Opens X) := sheafSectionsSupportedOutside X U
private abbrev d (X : TopCat.{0}) (U : Opens X) := ordinaryLocalizationCochainSequence X U
private abbrev h (X : TopCat.{0}) (U : Opens X) := ordinaryLocalizationCochainSequence_shortExact X U

/-- The right-hand term in the short exact cochain sequence, with the
scalar inherited from the ambient injective complex. -/
def restrictedAmbientInjectiveScalar (X : TopCat.{0}) (U : Opens X) (s : ℂ) :
    (d X U).X₃ ⟶ (d X U).X₃ :=
  ⟨((R X U).mapHomologicalComplex (.up ℤ)).map (complexInjectiveScalar X s)⟩

private def localizationSequenceScalar (X : TopCat.{0}) (U : Opens X) (s : ℂ) :
    d X U ⟶ d X U where
  τ₁ := relativeSupportComplexScalar X U s
  τ₂ := ⟨complexInjectiveScalar X s⟩
  τ₃ := restrictedAmbientInjectiveScalar X U s
  comm₁₂ := by
    apply (CochainComplex.Plus.ι (A X)).map_injective
    apply HomologicalComplex.Hom.ext
    funext n
    exact (sheafSectionsSupportedOutsideInclusion X U).naturality ((complexInjectiveScalar X s).f n)
  comm₂₃ := by
    apply (CochainComplex.Plus.ι (A X)).map_injective
    apply HomologicalComplex.Hom.ext
    funext n
    exact (toOpenRestrictionPushforward X U).naturality ((complexInjectiveScalar X s).f n)

theorem ordinaryLocalizationConnecting_injectiveScalar (X : TopCat.{0}) (U : Opens X) (s : ℂ) :
    let δ := (MumfordUpstream.BoundedBelowShortExactTriangle.triangle (d X U) (h X U)).mor₃
    δ ≫ ordinaryLocalizationSupportScalar X U s =
      (Q X).map (restrictedAmbientInjectiveScalar X U s) ≫ δ :=
  MumfordUpstream.BoundedBelowShortExactTriangle.triangleConnecting_naturality
    (d X U) (h X U) (localizationSequenceScalar X U s)

theorem ordinaryLocalizationBoundary_scalar_of_right (X : TopCat.{0}) (U : Opens X) (s : ℂ)
    (u : (ordinaryLocalizationTriangle X U).obj₂ ⟶ (ordinaryLocalizationTriangle X U).obj₂)
    (hu : (Q X).map (restrictedAmbientInjectiveScalar X U s) ≫ (additiveLocalizationArrowIso X U).hom.right =
      (additiveLocalizationArrowIso X U).hom.right ≫ u) :
    (ordinaryLocalizationTriangle X U).mor₂ ≫ ordinaryLocalizationSupportScalar X U s =
      u ≫ (ordinaryLocalizationTriangle X U).mor₂ := by
  let e := (Arrow.rightFunc (C := DerivedCategory.Plus (A X))).mapIso (additiveLocalizationArrowIso X U)
  have hInv : e.inv ≫ (Q X).map (restrictedAmbientInjectiveScalar X U s) = u ≫ e.inv := by
    apply (cancel_mono e.hom).mp
    change (Q X).map (restrictedAmbientInjectiveScalar X U s) ≫ e.hom = e.hom ≫ u at hu
    rw [Category.assoc,hu,e.inv_hom_id_assoc,Category.assoc,e.inv_hom_id]
    exact (Category.comp_id u).symm
  rw [ordinaryLocalizationTriangle_mor₂]
  change (e.inv ≫ _) ≫ _ = u ≫ e.inv ≫ _
  rw [Category.assoc,ordinaryLocalizationConnecting_injectiveScalar,← Category.assoc,hInv,Category.assoc]

#print axioms ordinaryLocalizationBoundary_scalar_of_right

end
end MumfordUpstream.ComplexSupportInjective
