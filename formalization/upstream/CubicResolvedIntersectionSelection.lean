import MumfordUpstream.CubicResolvedIntersectionHodge

/-! The native pure structure of the resolved cubic exists once the
actual boundary localization is available. The regular open is nonempty
because the two specified singular scheme points are closed and distinct. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory Set
open Mumford.Betti Mumford.CubicPlaneConfiguration
open Mumford.Coniveau (ProjectiveBoundaryLocalizationDegreeFive)
open MumfordUpstream.CompactWeightFourQuotient
open MumfordUpstream.CubicAlgebraicAmbient
open MumfordUpstream.CyclicPeriodCompactCurve (schemeComplexPoints_underlying_injective)
open OAI.AlgebraicGeometry.Betti.Scheme
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped TensorProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev A (q : CubicPlaneParameter) := coefficients q.rows q.2
private abbrev Z (q : CubicPlaneParameter) := cubicFamilyAlgebraicOver (A q)
private abbrev U (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (A q) = range (movingSectionAmbientPoint q.rows q.2)) :=
  movingCubicRegularOver q hJ

variable (q : CubicPlaneParameter)
  (hJ : cubicProjectiveJacobianLocus (A q) = range (movingSectionAmbientPoint q.rows q.2))

private theorem cubicPoint_underlying_isClosed (x : schemeComplexPoints (Z q)) :
    IsClosed ({schemeComplexPoints.underlying x} : Set (Z q).left) := by
  let : IsProper (Z q).hom := cubicFamilyAlgebraicOver_proper q
  let : IsProper (x.left ≫ (Z q).hom) := x.w.symm ▸ inferInstanceAs (IsProper (𝟙 _))
  let : IsProper x.left := IsProper.of_comp x.left (Z q).hom
  have h : IsClosed (range x.left) := by
    rw [← image_univ]
    exact x.left.isClosedMap _ isClosed_univ
  have hrange : range x.left = {schemeComplexPoints.underlying x} := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      have hPoint (a b : (Spec (.of ℂ) : Scheme)) : a = b := Subsingleton.elim _ _
      obtain rfl : z = schemeComplexPoints.basePoint := hPoint _ _
      exact mem_singleton _
    · rintro rfl
      exact ⟨schemeComplexPoints.basePoint,rfl⟩
  exact hrange ▸ h

theorem movingCubicRegularOver_nonempty [IsIntegral (Z q).left] :
    Nonempty (U q hJ).left := by
  let e := movingCubicPointHomeomorph (A q)
  let p (a : Fin 2) := e (cubicFamilySingularFibrePoint q hJ a)
  have hη : genericPoint (Z q).left ∉ movingCubicDeletedPoints q hJ := by
    rintro ⟨a,ha⟩
    change schemeComplexPoints.underlying (p a) = genericPoint (Z q).left at ha
    have h₁ (i : Fin 2) : schemeComplexPoints.underlying (p i) = schemeComplexPoints.underlying (p a) := by
      apply mem_singleton_iff.mp
      apply (genericPoint_specializes (schemeComplexPoints.underlying (p i))).mem_closed
        (cubicPoint_underlying_isClosed q (p a))
      exact mem_singleton_iff.mpr ha.symm
    have h₂ : schemeComplexPoints.underlying (p 0) = schemeComplexPoints.underlying (p 1) :=
      (h₁ 0).trans (h₁ 1).symm
    apply cubicFamilySingularFibrePoint_ne q hJ
    exact e.injective ((schemeComplexPoints_underlying_injective (Z q)) h₂)
  change Nonempty (movingCubicRegularOpen q hJ)
  exact ⟨⟨genericPoint (Z q).left,hη⟩⟩

/-- The dimension needed by the compact quotient is obtained from any
integral common open in a marked projective fourfold. -/
theorem cubicDimension_of_markedFourfold [IsIntegral (Z q).left]
    {T : Over OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveSpace.complexBase} [IsIntegral T.left]
    (k : T ⟶ U q hJ) [IsOpenImmersion k.left] (W : Variety) (v : T ⟶ W.toOver)
    [IsOpenImmersion v.left] (hW : W.complexDimension = 4) :
    TranscendenceDimension.schemeTranscendenceDimension (Z q).hom = 4 := by
  let j := k ≫ movingCubicRegularInclusion q hJ
  let : IsOpenImmersion j.left := inferInstanceAs
    (IsOpenImmersion (k.left ≫ (movingCubicRegularInclusion q hJ).left))
  let : IsIntegral W.toOver.left := W.property
  have h₁ := OpenFunctionField.schemeTranscendenceDimension_openImmersion j.left (Z q).hom
  have h₂ := OpenFunctionField.schemeTranscendenceDimension_openImmersion v.left W.toOver.hom
  rw [j.w] at h₁
  rw [v.w] at h₂
  exact h₁.symm.trans (h₂.trans (W.complexDimension_eq_transcendenceDimension.symm.trans hW))

/-- Choose the canonical pure structure on the native Deligne group by
resolving the whole regular locus and forming the pure restriction quotient. -/
theorem exists_cubicResolvedIntersectionPure
    (decomp : IsolatedFourfoldDecompositionImage) (localization : ProjectiveBoundaryLocalizationDegreeFive)
    [IsIntegral (Z q).left] (hZ : TranscendenceDimension.schemeTranscendenceDimension (Z q).hom = 4) :
    ∃ (W : Variety) (u : U q hJ ⟶ W.toOver) (d : W.toOver ⟶ W.toOver)
      (hI : (schemeBettiMap Q 4 u).hom.range = (cubicIH4ToAlgebraicRegularBetti q hJ).hom.range)
      (hK : RestrictionKernelStable W u),
      IsOpenImmersion u.left ∧ W.complexDimension = 4 ∧ d ≫ d = 𝟙 _ ∧
      u ≫ d = movingCubicRegularAlgebraicSign q hJ ≫ u ∧
      ∀ p k x, x ∈ (cubicResolvedIntersectionPure q hJ W u hI hK).piece p k →
        ((cubicFamilyIH4Sign q).toLinearMap.baseChange ℂ) x ∈
          (cubicResolvedIntersectionPure q hJ W u hI hK).piece p k := by
  let : Nonempty (U q hJ).left := movingCubicRegularOver_nonempty q hJ
  obtain ⟨W,f,u,d,hf,hu,hDim,hpb,hd,hs,_⟩ := exists_cubicRegularProjectiveResolution q hJ
  let : IsOpenImmersion u.left := hu
  have hW : W.complexDimension = 4 := hDim.trans hZ
  have hI := cubicRegularProjectiveResolution_image_eq q hJ decomp W hW f u hf hpb
  have hK := compactFourfoldRestrictionKernelStable W u localization hW
  exact ⟨W,u,d,hI,hK,hu,hW,hd,hs,cubicResolvedIntersectionPure_signPreservesHodge q hJ W u hI hK d hs⟩

#print axioms movingCubicRegularOver_nonempty
#print axioms cubicDimension_of_markedFourfold
#print axioms exists_cubicResolvedIntersectionPure

end
end MumfordUpstream.CubicAmbientTopology
