import MumfordUpstream.ProjectiveBoundaryAtlasPieces
import MumfordUpstream.ProjectiveBoundaryLocalization
import MumfordUpstream.ComplexPointsOfProperImages
import MumfordUpstream.ProperCoverGysinTransfer
import MumfordUpstream.BoundaryLocalizationFromNeighborhood

/-! From localization for an SNC divisor to localization for an arbitrary proper cover. -/

namespace Mumford.Coniveau

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set TopologicalSpace Mumford.Betti
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.CycleClass.Geometric.GenericPoint
open OAI.AlgebraicGeometry.Cycles.Functoriality
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence
open MumfordUpstream.GaussianWeierstrassGraphComparison
open MumfordUpstream.SurjectiveComplexPoints

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

private abbrev CS := Over ProjectiveSpace.complexBase

private theorem snc_divisor_degree {U : CS} {W : Variety} {u : U ⟶ W.toOver}
    (D : CompactSNCBoundary W u) (hW : 5 + 5 = 2 * W.complexDimension) (i : Fin D.count) :
    3 + 5 = 2 * (D.component i).complexDimension := by
  have hi := D.codimOne i
  omega

/-- Degree-five localization on the actual compact SNC boundary of a
marked smooth projective fivefold. -/
def ProjectiveSNCBoundaryLocalizationDegreeFive : Prop :=
  ∀ {U : CS} (W : Variety) (u : U ⟶ W.toOver), IsOpenImmersion u.left →
    (D : CompactSNCBoundary W u) → (hW : 5 + 5 = 2 * W.complexDimension) →
    supportedCohomology W (range (schemeComplexPoints.map u))ᶜ 5 ≤
      ⨆ i, (pushforward (D.inclusion i) 3 5 5 (snc_divisor_degree D hW i) hW).range

private theorem snc_complexPoint_boundary {U : CS} {W : Variety} (u : U ⟶ W.toOver)
    [IsOpenImmersion u.left] (D : CompactSNCBoundary W u) :
    (range (schemeComplexPoints.map u))ᶜ = ⋃ i, range (pointsMap (D.inclusion i)) := by
  let : ∀ i, IsClosedImmersion (D.inclusion i).left := D.closedInclusion
  ext x
  change x ∉ range (schemeComplexPoints.map u) ↔ x ∈ ⋃ i, range (schemeComplexPoints.map (D.inclusion i))
  rw [complexPoint_mem_image_iff u]
  change x.underlying ∈ (range u.left)ᶜ ↔ _
  rw [D.boundary]
  simp only [mem_iUnion,complexPoint_mem_image_iff]

/-- Detection on a neighborhood of the compact SNC boundary gives the
Gysin inclusion needed for the proper-cover reduction. -/
theorem projectiveSNCBoundaryLocalizationDegreeFive_of_neighborhoodDetection
    (hDetect : ∀ {U : CS} (W : Variety) (u : U ⟶ W.toOver), IsOpenImmersion u.left →
      (D : CompactSNCBoundary W u) → ∀ b : W.rationalCohomology 5,
      (∀ i, pullback (D.inclusion i) 5 b = 0) → ∃ N : Opens W.analyticSpace,
        (range (schemeComplexPoints.map u))ᶜ ⊆ N ∧
        subspaceCohomologyRestriction (ModuleCat.of ℚ ℚ) (TopCat.of W.analyticSpace) N 5 b = 0) :
    ProjectiveSNCBoundaryLocalizationDegreeFive := by
  intro U W u hOpen D hW
  let : IsOpenImmersion u.left := hOpen
  have hB := snc_complexPoint_boundary u D
  rw [hB]
  apply supportedCohomology_le_divisorGysin_of_neighborhood_detection W hW D.count
    D.component D.inclusion (snc_divisor_degree D hW)
  intro b hb
  obtain ⟨N,hN,hC⟩ := hDetect W u hOpen D b hb
  refine ⟨N,?_,hC⟩
  change (⋃ i, range (pointsMap (D.inclusion i))) ⊆ N
  exact hB ▸ hN

private theorem genericPoint_not_mem_image_of_smaller_dimension {X E : Variety}
    (j : E.toOver ⟶ X.toOver) [IsProper j.left] (hDim : E.complexDimension < X.complexDimension) :
    genericPoint X.carrier ∉ range j.left := by
  intro h
  let : IsIntegral X.toOver.left := X.property
  let : IsIntegral E.toOver.left := E.property
  let : IsProper X.toOver.hom := X.presentation.isProper
  let : IsProper E.toOver.hom := E.presentation.isProper
  change genericPoint X.toOver.left ∈ range j.left at h
  have hDense : DenseRange j.left :=
    (dense_iff_closure_eq.mpr (genericPoint_spec X.toOver.left)).mono (singleton_subset_iff.mpr h)
  have hη : j.left (genericPoint E.toOver.left) = genericPoint X.toOver.left := by
    apply IsGenericPoint.eq _ (genericPoint_spec X.toOver.left)
    simpa only [image_univ,hDense.closure_range] using (genericPoint_spec E.toOver.left).image j.left.continuous
  let : Algebra ℂ X.toOver.left.functionField := FunctionFieldScalar.functionFieldScalarAlgebra X.toOver.hom
  let : Algebra ℂ E.toOver.left.functionField :=
    FunctionFieldScalar.functionFieldScalarAlgebra (j.left ≫ X.toOver.hom)
  let e := FunctionFields.Construction.genericFieldAlgHom j.left hη X.toOver.hom
  have he := trdeg_le_of_injective e e.injective
  rw [← TranscendenceDimension.schemeTranscendenceDimension_cast X.toOver.hom,
    ← TranscendenceDimension.schemeTranscendenceDimension_cast (j.left ≫ X.toOver.hom),j.w] at he
  have h₁ : TranscendenceDimension.schemeTranscendenceDimension X.toOver.hom = X.complexDimension :=
    X.complexDimension_eq_transcendenceDimension.symm
  have h₂ : TranscendenceDimension.schemeTranscendenceDimension E.toOver.hom = E.complexDimension :=
    E.complexDimension_eq_transcendenceDimension.symm
  rw [h₁,h₂] at he
  exact (not_lt_of_ge (by exact_mod_cast he)) hDim

/-- The SNC localization theorem suffices for the entire proper-cover
form of degree-five Gysin localization. -/
theorem projectiveBoundaryLocalizationDegreeFive_of_snc
    (hsnc : ProjectiveSNCBoundaryLocalizationDegreeFive) : ProjectiveBoundaryLocalizationDegreeFive := by
  intro X hX k E j hProper hE
  let : IsIntegral X.toOver.left := X.property
  let : Smooth X.toOver.hom := X.presentation.smooth
  let : ∀ i, IsProper (j i).left := hProper
  obtain ⟨O,ι,hι,hOpen,hO,hOAnalytic⟩ := properCover_open_points X E j hProper
  have hGeneric : genericPoint X.toOver.left ∈ O := (hO _).mpr (by
    rintro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact genericPoint_not_mem_image_of_smaller_dimension (j i) (by have h := hE i; omega) hi)
  let U := Over.mk (O.ι ≫ X.toOver.hom)
  let : Nonempty U.left := ⟨⟨genericPoint X.toOver.left,hGeneric⟩⟩
  let : IsIntegral U.left := isIntegral_of_isOpenImmersion O.ι
  let : Smooth U.hom := inferInstanceAs (Smooth (O.ι ≫ X.toOver.hom))
  let : IsOpenImmersion ι.left := hOpen
  obtain ⟨W,p,u,_,hp,hu,hup,hPull,_,_,⟨D⟩⟩ := equivariantProjectiveLogResolutionForInvolution
    ι (𝟙 U) inferInstance inferInstance inferInstance ⟨X.presentation.projective⟩ hOpen
      (by
        refine ⟨ι.left.isOpenEmbedding.isOpen_range.dense ?_⟩
        exact range_nonempty ι.left) (Category.id_comp _)
  let : IsOpenImmersion u.left := hu
  let : IsIntegral W.toOver.left := W.property
  let : IsProper p.left := hp
  have huDim := OpenFunctionField.schemeTranscendenceDimension_openImmersion u.left W.toOver.hom
  have hιDim := OpenFunctionField.schemeTranscendenceDimension_openImmersion ι.left X.toOver.hom
  rw [u.w] at huDim
  rw [ι.w] at hιDim
  have hDim : W.complexDimension = X.complexDimension :=
    W.complexDimension_eq_transcendenceDimension.trans
      (huDim.symm.trans (hιDim.trans X.complexDimension_eq_transcendenceDimension.symm))
  have hW : 5 + 5 = 2 * W.complexDimension := hDim.symm ▸ hX
  have hPGen : p.left (genericPoint W.toOver.left) = genericPoint X.toOver.left := by
    rw [← genericPoint_eq_of_isOpenImmersion u.left,← genericPoint_eq_of_isOpenImmersion ι.left]
    change (u.left ≫ p.left) (genericPoint U.left) = _
    rw [show u.left ≫ p.left = ι.left from congrArg Over.Hom.left hup]
  let degree : ℚ := (p.left.residueDegree (genericPoint W.toOver.left) : ℚ)
  have hDegree : degree ≠ 0 := by
    change (p.left.residueDegree (genericPoint W.carrier) : ℚ) ≠ 0
    exact_mod_cast (Nat.ne_of_gt (residueDegree_pos_of_genericPoint_eq_dimensions p hPGen hDim))
  let G := ⨆ i, (pushforward (j i) 3 5 5 (hE i) hX).range
  have hMap : (⨆ i, (pushforward (D.inclusion i) 3 5 5 (snc_divisor_degree D hW i) hW).range) ≤
      G.comap (pushforward p 5 5 5 hW hX) := by
    apply iSup_le
    intro i
    let f := D.inclusion i ≫ p
    let x := genericPoint (D.component i).carrier
    let y := (D.inclusion i).left x
    have hy : y ∉ range u.left := by
      change y ∈ (range u.left)ᶜ
      rw [D.boundary]
      exact mem_iUnion.mpr ⟨i,⟨x,rfl⟩⟩
    have hyO : p.left y ∉ O := by
      intro h
      let a : U.left := ⟨p.left y,h⟩
      have ha : ι.left a = p.left y := by rw [hι]; rfl
      obtain ⟨z,_,hz⟩ := Scheme.exists_preimage_of_isPullback hPull a y ha
      exact hy ⟨z,hz⟩
    have hSome : p.left y ∈ ⋃ a, range (j a).left :=
      not_not.mp (fun h => hyO ((hO _).mpr h))
    obtain ⟨b,hb⟩ := mem_iUnion.mp hSome
    have hTrans := pushforward_range_le_properCover f (j b) hb 3 3 5
      (snc_divisor_degree D hW i) (hE b) 5 hX
    rintro _ ⟨a,rfl⟩
    change pushforward p 5 5 5 hW hX (pushforward (D.inclusion i) 3 5 5 (snc_divisor_degree D hW i) hW a) ∈ G
    rw [pushforward_comp_eval]
    exact (le_iSup (fun c => (pushforward (j c) 3 5 5 (hE c) hX).range) b) (hTrans ⟨a,rfl⟩)
  intro a ha
  have ha' : pullback p 5 a ∈ supportedCohomology W (range (schemeComplexPoints.map u))ᶜ 5 := by
    have ha₀ := hOAnalytic.symm ▸ ha
    apply pullback_mem_supportedCohomology p _ 5 ha₀
    change schemeComplexPoints.map p ⁻¹' (range (schemeComplexPoints.map ι))ᶜ ⊆ (range (schemeComplexPoints.map u))ᶜ
    rintro x hx ⟨z,rfl⟩
    apply hx
    refine ⟨z,Over.OverMorphism.ext ?_⟩
    change z.left ≫ ι.left = (z.left ≫ u.left) ≫ p.left
    rw [Category.assoc,show u.left ≫ p.left = ι.left from congrArg Over.Hom.left hup]
  have hPush : pushforward p 5 5 5 hW hX (pullback p 5 a) ∈ G :=
    hMap (hsnc W u hu D hW ha')
  have hAct := pushforward_pullback_of_genericPoint p hp hPGen 5 5 hW hX a
  have hScale : degree • a ∈ G := hAct ▸ hPush
  have hRes : degree⁻¹ • (degree • a) ∈ G := G.smul_mem _ hScale
  rw [smul_smul,inv_mul_cancel₀ hDegree,one_smul] at hRes
  exact hRes

#print axioms projectiveBoundaryLocalizationDegreeFive_of_snc
#print axioms projectiveSNCBoundaryLocalizationDegreeFive_of_neighborhoodDetection

end
end Mumford.Coniveau
