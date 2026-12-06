import MumfordUpstream.CubicRelativeMovingRegular
import MumfordUpstream.CubicRelativeStrictCenterSmooth
import MumfordUpstream.StrictTransformScalarOpen
import MumfordUpstream.CubicMovingRegularScheme
import MumfordUpstream.CubicResolvedIntersectionSelection
import MumfordUpstream.RelativeSectionPoint

/-! The marked open in the scalar strict family is the actual regular
open used to define the cubic intersection cohomology. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set MvPolynomial
open Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open CubicAlgebraicAmbient CubicAlgebraicDivisorGlobal CubicAlgebraicFormsModel
open CubicWitnessFiniteAffineAmbient
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option maxRecDepth 10000

local notation "R" => CertifiedFrameRing
private abbrev C := framedCoefficients.map frameToCertified
private abbrev c (q : CertifiedCubicPlaneParameter) := coefficients q.val.rows q.val.2
private abbrev e (q : CertifiedCubicPlaneParameter) := certifiedFrameEvalAlg q
private abbrev s (q : CertifiedCubicPlaneParameter) := Spec.map (CommRingCat.ofHom (e q).toRingHom)
private abbrev j (q : CertifiedCubicPlaneParameter) := cubicDivisorToAmbient (c q)
private abbrev b := cubicRelativeAmbientProjection R

private theorem scalarCentre_preimage (q : CertifiedCubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (c q) = range (movingSectionAmbientPoint q.val.rows q.val.2))
    (i : Fin 2) :
    (j q ≫ cubicComplexAmbientFibre (e q)) ⁻¹' range (cubicRelativeSection (certifiedRelativeCenter i)) =
      {schemeComplexPoints.underlying (movingCubicPointHomeomorph (c q)
        (cubicFamilySingularFibrePoint q.val hJ i))} := by
  let x := movingCubicPointHomeomorph (c q) (cubicFamilySingularFibrePoint q.val hJ i)
  have hx : x.left ≫ j q = cubicComplexSection (e q ∘ certifiedRelativeCenter i) := by
    have hm := movingCubicPointHomeomorph_inclusion (c q) (cubicFamilySingularFibrePoint q.val hJ i)
    have he := congrArg Over.Hom.left hm
    change x.left ≫ j q = (compactAmbientPointHomeomorph
      (movingSectionAmbientPoint q.val.rows q.val.2 i)).left at he
    exact he.trans ((movingSection_algebraic q.val.rows q.val.2 i).trans
      (congrArg cubicComplexSection (certifiedRelativeCenter_specializes q i).symm))
  have hS := OpenModification.section_range_of_cartesian
    (cubicComplexAmbientFibre_section (e q) (certifiedRelativeCenter i))
  have hP : range x.left = {schemeComplexPoints.underlying x} := by
    let p : Spec (.of ℂ) := schemeComplexPoints.basePoint
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      have hz : (show ↥(Spec (.of ℂ)) from z) = p := Subsingleton.elim _ _
      exact Set.mem_singleton_iff.mpr (congrArg (fun y : ↥(Spec (.of ℂ)) => x.left y) hz)
    · rintro rfl
      exact ⟨p,rfl⟩
  change (j q) ⁻¹' ((cubicComplexAmbientFibre (e q)) ⁻¹'
      range (cubicRelativeSection (certifiedRelativeCenter i))) = _
  rw [← hS,← hx]
  apply Set.ext
  intro y
  change (j q y ∈ range (x.left ≫ j q)) ↔ y ∈ {schemeComplexPoints.underlying x}
  rw [← hP]
  exact ⟨fun ⟨p,h⟩ => ⟨p,(j q).isClosedEmbedding.injective h⟩,
    fun ⟨p,h⟩ => ⟨p,congrArg (j q) h⟩⟩

variable (D : Fin 2 → Fin 4 → BranchPolynomial R) (hD : ∀ i j, (D i j).IsHomogeneous 2)
  (Z : RelativeClosedCubic C)

private abbrev M := certifiedRelativeCorrectedModification D hD
private abbrev π := relativeCubicStrictStructure certifiedRelativeFrameEquiv certifiedRelativeCenter
  certifiedRelativeFrameEquiv_origin D hD C Z
private abbrev V := relativeCubicStrictRegularOpen certifiedRelativeFrameEquiv certifiedRelativeCenter
  certifiedRelativeFrameEquiv_origin D hD C Z
private abbrev k := strictTransformInclusion (M D hD).toBase Z.inclusion (M D hD).outside

private theorem movingRegular_preimage (q : CertifiedCubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (c q) = range (movingSectionAmbientPoint q.val.rows q.val.2)) :
    movingCubicRegularOpen q.val hJ =
      (j q ≫ cubicComplexAmbientFibre (e q)) ⁻¹ᵁ (M D hD).outside := by
  apply TopologicalSpace.Opens.ext
  have hO : ((M D hD).outside : Set (cubicRelativeAmbient R)) =
      (range (cubicRelativeSection (certifiedRelativeCenter 0)) ∪
        range (cubicRelativeSection (certifiedRelativeCenter 1)))ᶜ :=
    cubicRelativeCorrectedModification_outside_carrier certifiedRelativeFrameEquiv certifiedRelativeCenter
      certifiedRelativeFrameEquiv_origin D hD
  change (movingCubicDeletedPoints q.val hJ)ᶜ =
    (j q ≫ cubicComplexAmbientFibre (e q)) ⁻¹' ((M D hD).outside : Set (cubicRelativeAmbient R))
  rw [hO,Set.preimage_compl,Set.preimage_union,scalarCentre_preimage q hJ 0,scalarCentre_preimage q hJ 1]
  congr 1
  ext y
  let x (i : Fin 2) := schemeComplexPoints.underlying
    (movingCubicPointHomeomorph (c q) (cubicFamilySingularFibrePoint q.val hJ i))
  change (∃ l : Fin 2, x l = y) ↔ y = x 0 ∨ y = x 1
  constructor
  · rintro ⟨i,h⟩
    fin_cases i
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact ⟨0,h.symm⟩
    · exact ⟨1,h.symm⟩

local instance : IsNoetherianRing R := by
  letI : Algebra.FiniteType ℂ R := certifiedFrameRing_finiteType
  exact Algebra.FiniteType.isNoetherianRing ℂ R

theorem certifiedRelativeStrictOutside_nonempty (q : CertifiedCubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (c q) = range (movingSectionAmbientPoint q.val.rows q.val.2))
    [IsIntegral (cubicFamilyAlgebraicOver (c q)).left] :
    ((M D hD).outside : Set (cubicRelativeAmbient R)).Nonempty := by
  let W := movingCubicRegularOpen q.val hJ
  obtain ⟨x⟩ := movingCubicRegularOver_nonempty q.val hJ
  refine ⟨(j q ≫ cubicComplexAmbientFibre (e q)) (W.ι x),?_⟩
  change W.ι x ∈ (j q ≫ cubicComplexAmbientFibre (e q)) ⁻¹ᵁ (M D hD).outside
  rw [← movingRegular_preimage D hD q hJ]
  exact x.property

private theorem exists_scalarOriginalPullback (q : CertifiedCubicPlaneParameter) :
    ∃ a : (cubicFamilyAlgebraicOver (c q)).left ⟶ Z.scheme,
      IsPullback a (cubicFamilyAlgebraicOver (c q)).hom (Z.inclusion ≫ b) (s q) ∧
      a ≫ Z.inclusion = j q ≫ cubicComplexAmbientFibre (e q) := by
  have hCoefficients : C.map (e q).toRingHom = c q := certifiedRelativeCoefficients_specialize q
  let H₀ (A : CubicCoefficients ℂ) := ∃ a : cubicDivisorScheme A ⟶ Z.scheme,
    IsPullback a (cubicDivisorToAmbient A) Z.inclusion (cubicComplexAmbientFibre (e q))
  have hRel₀ : H₀ (C.map (e q).toRingHom) := cubicRelativeDivisor_fibre (e q) Z
  have hRel : H₀ (c q) := Eq.mp (congrArg H₀ hCoefficients) hRel₀
  obtain ⟨a,H⟩ := hRel
  refine ⟨a,?_,H.w⟩
  have P := H.paste_vert (cubicComplexAmbientFibre_isPullback (e q))
  change IsPullback a (j q ≫ (CubicAlgebraicBaseProjection.cubicAmbientProjection ≫ _)) (Z.inclusion ≫ b) (s q)
  rw [← cubicAmbient_structure_eq]
  exact P

private theorem exists_certifiedScalarStrict_markedOpen_scheme
    (q : CertifiedCubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (c q) = range (movingSectionAmbientPoint q.val.rows q.val.2)) :
    ∃ u : (movingCubicRegularOver q.val hJ).left ⟶ pullback (π D hD Z) (s q),
      ∃ hu : IsOpenImmersion u, letI := hu
      u.opensRange = pullback.fst (π D hD Z) (s q) ⁻¹ᵁ V D hD Z ∧
      u ≫ pullback.snd (π D hD Z) (s q) = (movingCubicRegularOver q.val hJ).hom ∧
      u ≫ pullback.fst (π D hD Z) (s q) ≫ k D hD Z ≫ (M D hD).toBase =
        (movingCubicRegularInclusion q.val hJ).left ≫ j q ≫ cubicComplexAmbientFibre (e q) := by
  letI : IsClosedImmersion Z.inclusion := Z.closed
  let m := M D hD
  let : IsProper m.toBase := certifiedRelativeCorrectedModification_proper D hD
  let : IsLocallyNoetherian (cubicRelativeAmbient R) := LocallyOfFiniteType.isLocallyNoetherian b
  let : IsLocallyNoetherian m.globalModel := LocallyOfFiniteType.isLocallyNoetherian m.toBase
  let w := pullback.fst m.toBase Z.inclusion
  let : IsClosedImmersion w := inferInstanceAs (IsClosedImmersion (pullback.fst m.toBase Z.inclusion))
  let : IsLocallyNoetherian (pullback m.toBase Z.inclusion) := LocallyOfFiniteType.isLocallyNoetherian w
  let : QuasiCompact (strictTransformParameter m.toBase Z.inclusion m.outside) := inferInstanceAs
    (QuasiCompact ((strictTransformOffOpen m.toBase Z.inclusion m.outside).ι ≫ w))
  obtain ⟨a,P,hA⟩ := exists_scalarOriginalPullback Z q
  let Y := cubicFamilyAlgebraicOver (c q)
  let i := movingCubicRegularInclusion q.val hJ
  have hi : i.left.opensRange = a ⁻¹ᵁ (Z.inclusion ⁻¹ᵁ (M D hD).outside) := by
    change (movingCubicRegularOpen q.val hJ).ι.opensRange = _
    rw [(movingCubicRegularOpen q.val hJ).opensRange_ι,← Scheme.Hom.comp_preimage,hA]
    exact movingRegular_preimage D hD q hJ
  obtain ⟨u,hu,hRange,hOver,hAmbient⟩ := exists_scalarStrictTransform_markedOpen (M D hD) Z.inclusion b
    (s q) a Y.hom P i.left hi
  exact ⟨u,hu,hRange,hOver.trans i.w,hAmbient.trans (congrArg (i.left ≫ ·) hA)⟩

theorem exists_certifiedScalarStrict_markedOpen
    (q : CertifiedCubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (c q) = range (movingSectionAmbientPoint q.val.rows q.val.2)) :
    ∃ u : movingCubicRegularOver q.val hJ ⟶ Over.mk (pullback.snd (π D hD Z) (s q)),
      ∃ hu : IsOpenImmersion u.left, letI := hu
      u.left.opensRange = pullback.fst (π D hD Z) (s q) ⁻¹ᵁ V D hD Z ∧
      u.left ≫ pullback.fst (π D hD Z) (s q) ≫ k D hD Z ≫ (M D hD).toBase =
        (movingCubicRegularInclusion q.val hJ).left ≫ j q ≫ cubicComplexAmbientFibre (e q) := by
  obtain ⟨u,hu,hRange,hOver,hAmbient⟩ := exists_certifiedScalarStrict_markedOpen_scheme D hD Z q hJ
  exact ⟨Over.homMk u hOver,hu,hRange,hAmbient⟩

#print axioms exists_certifiedScalarStrict_markedOpen
#print axioms certifiedRelativeStrictOutside_nonempty

end
end MumfordUpstream.CubicAmbientTopology
