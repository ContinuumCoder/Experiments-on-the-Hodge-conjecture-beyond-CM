import MumfordUpstream.CurveDeletedFiberSupport
import MumfordUpstream.SupportedPushforward
import OAI.AlgebraicGeometry.CycleClass.Thom.Scheme.ClosedImmersion
import OAI.AlgebraicGeometry.CycleClass.Thom.Immersion.CompactStageNaturality
import OAI.AlgebraicTopology.Duality.Poincare.CapRelativeTrace

/-! # Coniveau of the support of a smooth omitted divisor -/

namespace MumfordUpstream.CurveSmoothFiberThomSupport

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set TopologicalSpace
open Mumford.Coniveau MumfordUpstream.CurveDeletedFiberSupport
open OAI.AlgebraicGeometry.CycleClass.Thom.Scheme.ClosedImmersion.Constructions
open OAI.AlgebraicGeometry.CycleClass.Thom.Immersion.CompactStageNaturality.Constructions.Construction
open OAI.AlgebraicGeometry.CycleClass.Thom.Immersion.SupportedThomSource.Constructions.Construction
open OAI.AlgebraicGeometry.CycleClass.Thom.Immersion.SourceSheaf.Constructions.Construction
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.OpenEmbeddingExtension.Constructions
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open OAI.AlgebraicTopology.Cohomology.Singular.Representatives
open OAI.AlgebraicTopology.Duality.Poincare.CapRelativeTrace
open OAI.AlgebraicTopology.Duality.Poincare.SupportCohomologyMayerVietoris

noncomputable section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

private abbrev Q := ModuleCat.of ℚ ℚ

/-- For a smooth projective divisor, every ambient degree-five class
supported on the divisor has coniveau two if its source H³ has coniveau one.
The Thom square uses the original compact support and its actual image. -/
theorem smoothDivisor_support_mem_coniveau_two {D X : Variety} (i : D.toOver ⟶ X.toOver)
    (hi : IsClosedImmersion i.left) (hDim : D.complexDimension + 1 = X.complexDimension)
    (h₃ : geometricConiveau D 1 3 = ⊤) (a : X.rationalCohomology 5)
    (ha : a ∈ supportedCohomology X (range (Mumford.Betti.pointsMap i)) 5) :
    a ∈ geometricConiveau X 2 5 := by
  let : IsClosedImmersion i.left := hi
  let : IsIntegral D.toOver.left := D.property
  let : IsIntegral X.toOver.left := X.property
  let : Smooth D.toOver.hom := D.presentation.smooth
  let : Smooth X.toOver.hom := X.presentation.smooth
  let Z := schemeClosedImmersion i 1 hDim
  obtain ⟨τ, hτ⟩ := cochainClass_surjective
    (relativeSingularCochains Q (TopCat.of X.analyticSpace)
      (Z.regularThomComplementOpen : Set X.analyticSpace)) 2 Z.regularThomClass
  let J (K : Compacts D.analyticSpace) : Compacts X.analyticSpace :=
    embeddingCompactImage (regularSourceInclusionMap (schemeManifold X.toOver) Z) K
  let E (K : Compacts D.analyticSpace) :
      rationalSupportCohomology (TopCat.of D.analyticSpace) (K : Set D.analyticSpace) 3 ≅
        rationalSupportCohomology (TopCat.of X.analyticSpace) (J K : Set X.analyticSpace) 5 :=
    regularSourceCompactThomStageIso Z τ hτ K 3
  let U : Compacts D.analyticSpace := ⊤
  have hU : (U : Set D.analyticSpace) = univ := Compacts.coe_top
  have hJ (K : Compacts D.analyticSpace) : (J K : Set X.analyticSpace) =
      (Mumford.Betti.pointsMap i) '' (K : Set D.analyticSpace) := rfl
  have hJU : (J U : Set X.analyticSpace) = range (Mumford.Betti.pointsMap i) := by
    rw [hJ, hU, image_univ]
  rw [← hJU] at ha
  obtain ⟨y, hy⟩ := ha
  change forgetSupported (TopCat.of X.analyticSpace) (J U : Set X.analyticSpace) 5 y = a at hy
  let b := (E U).inv y
  let b₀ := forgetSupported (TopCat.of D.analyticSpace) (U : Set D.analyticSpace) 3 b
  have hb₀ : b₀ ∈ geometricConiveau D 1 3 := by rw [h₃]; trivial
  obtain ⟨T, hT⟩ := (mem_geometricConiveau_iff D 1 3 b₀).mp hb₀
  have hbs : b₀ ∈ supportedCohomology D T.points 3 := by
    rw [supportedCohomology_eq_ker, LinearMap.mem_ker]
    exact hT
  obtain ⟨c, hc⟩ := hbs
  let K : Compacts D.analyticSpace := ⟨T.points, T.isClosed_points.isCompact⟩
  have hKU : K ≤ U := le_top
  have hforget_inj : Function.Injective (forgetSupported (TopCat.of D.analyticSpace)
      (U : Set D.analyticSpace) 3) := by
    change Function.Injective (relativeCohomologyInclusion Q (TopCat.of D.analyticSpace)
      (U : Set D.analyticSpace)ᶜ 3)
    rw [hU, compl_univ, ← relativeEmptyCohomologyIso_hom]
    exact (ConcreteCategory.bijective_of_isIso _).injective
  have he : supportCohomologyEnlargement (TopCat.of D.analyticSpace) hKU 3 c = b := by
    apply hforget_inj
    exact (ConcreteCategory.congr_hom (enlargement_forget (TopCat.of D.analyticSpace) hKU 3) c).trans hc
  have hKJU : J K ≤ J U := embeddingCompactImage_mono (regularSourceInclusionMap (schemeManifold X.toOver) Z) hKU
  have hn := regularSourceCompactThomStageIso_naturality Z τ hτ hKU 3
  change supportCohomologyEnlargement (TopCat.of D.analyticSpace) hKU 3 ≫ (E U).hom =
    (E K).hom ≫ supportCohomologyEnlargement (TopCat.of X.analyticSpace) hKJU 5 at hn
  have hn' := ConcreteCategory.congr_hom hn c
  change (E U).hom (supportCohomologyEnlargement (TopCat.of D.analyticSpace) hKU 3 c) =
    supportCohomologyEnlargement (TopCat.of X.analyticSpace) hKJU 5 ((E K).hom c) at hn'
  have hb : (E U).hom b = y := ConcreteCategory.congr_hom (E U).inv_hom_id y
  rw [he, hb] at hn'
  have ha' : a ∈ supportedCohomology X (J K : Set X.analyticSpace) 5 := by
    refine ⟨(E K).hom c, ?_⟩
    have e := ConcreteCategory.congr_hom (enlargement_forget (TopCat.of X.analyticSpace) hKJU 5) ((E K).hom c)
    change forgetSupported (TopCat.of X.analyticSpace) (J U : Set X.analyticSpace) 5
        (supportCohomologyEnlargement (TopCat.of X.analyticSpace) hKJU 5 ((E K).hom c)) = _ at e
    exact e.symm.trans ((congrArg (forgetSupported (TopCat.of X.analyticSpace) (J U : Set X.analyticSpace) 5) hn'.symm).trans hy)
  have hproper : IsProper i.left := inferInstance
  let R := T.properImage i hproper (s := 2) (by omega)
  have hR : (J K : Set X.analyticSpace) ⊆ R.points := by
    rw [hJ]
    exact image_subset_iff.mpr (Support.mapsTo_properImage i hproper T (s := 2) (by omega))
  exact (le_iSup (fun D : Support X 2 => supportedCohomology X D.points 5) R)
    (supportedCohomology_mono X hR 5 ha')

/-- If all omitted fibres are smooth divisors with H³ of coniveau one,
the actual compact degree-five restriction kernel has coniveau two. -/
theorem smoothOmittedFibres_restriction_kernel_geometricConiveau {X : Variety} {B : TopCat.{0}} [T1Space B]
    (p : TopCat.of X.analyticSpace ⟶ B) (S : Finset B)
    (hF : ∀ b ∈ S, ∃ (D : Variety) (i : D.toOver ⟶ X.toOver),
      IsClosedImmersion i.left ∧ D.complexDimension + 1 = X.complexDimension ∧
      geometricConiveau D 1 3 = ⊤ ∧ range (Mumford.Betti.pointsMap i) = p ⁻¹' {b}) :
    (subspaceCohomologyRestriction Q (TopCat.of X.analyticSpace) (p ⁻¹' (S : Set B)ᶜ) 5).hom.ker ≤
      geometricConiveau X 2 5 := by
  rw [deletedFibres_restriction_kernel]
  apply iSup_le fun b => iSup_le fun hb => ?_
  obtain ⟨D, i, hi, hDim, h₃, hFiber⟩ := hF b hb
  intro a ha
  apply smoothDivisor_support_mem_coniveau_two i hi hDim h₃ a
  rw [hFiber]
  exact ha

#print axioms smoothDivisor_support_mem_coniveau_two
#print axioms smoothOmittedFibres_restriction_kernel_geometricConiveau

end

end MumfordUpstream.CurveSmoothFiberThomSupport
