import MumfordUpstream.CubicAlgebraicBaseProjection
import MumfordUpstream.CubicProjectiveBasePullback

/-! Properness of the actual glued compact cubic. -/

namespace MumfordUpstream.CubicAlgebraicBaseProjection

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicDivisorGlobal CubicProjectiveBaseTransition
open CubicProjectiveBasePullback Mumford.CubicDivisorTransition
open OAI.PiExponent.ProjectiveLine

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

set_option maxHeartbeats 550000

private abbrev π := projectiveStructure chartBase
private abbrev D : (Spec (.of chartBase)).Opens := PrimeSpectrum.basicOpen (Polynomial.X : chartBase)

theorem infinityOverlap_range : overlapToInfinity.opensRange = π ⁻¹ᵁ D := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap chartBase overlapBase))
  have : IsOpenImmersion f := IsOpenImmersion.of_isLocalization (Polynomial.X : chartBase)
  have h : IsPullback overlapToInfinity (projectiveStructure overlapBase) π f :=
    coefficientLocalization_isPullback chartBase overlapBase Polynomial.X
  have he := h.isoPullback_inv_fst
  have hf : f.opensRange = D := zeroChartOverlap_opensRange ℂ
  have hIso : (pullback.fst π f).opensRange = overlapToInfinity.opensRange := by
    apply TopologicalSpace.Opens.ext
    change Set.range (pullback.fst π f) = Set.range overlapToInfinity
    rw [← he]
    exact congrArg (fun U : affineBaseModel.Opens => (U : Set affineBaseModel))
      (Scheme.Hom.opensRange_comp_of_isIso h.isoPullback.inv overlapToInfinity)
  rw [← hIso, ← hf]
  exact Scheme.Hom.opensRange_pullbackFst f π

private theorem finiteOverlap_range : overlapToFinite.opensRange = π ⁻¹ᵁ D := by
  unfold overlapToFinite
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_comp_of_isIso, infinityOverlap_range]

private theorem chart_preimage_components (i : Bool) :
    cubicAmbientProjection ⁻¹ᵁ (chartMap ℂ (!i)).opensRange = (chartImmersion i).opensRange := by
  apply le_antisymm
  · intro x hx
    have h : x ∈ finiteOpen ⊔ infinityOpen := baseOpens_cover ▸ trivial
    rcases h with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · cases i
      · exact ⟨y, rfl⟩
      · have hy : π y ∈ D := by
          change cubicAmbientProjection (chartImmersion false y) ∈ (chartMap ℂ false).opensRange at hx
          rw [← Scheme.Hom.comp_apply, cubicAmbientProjection_chart] at hx
          change π y ∈ chartMap ℂ true ⁻¹ᵁ (chartMap ℂ (!true)).opensRange at hx
          rw [chartMap_preimage_other] at hx
          exact hx
        obtain ⟨z, hz⟩ : y ∈ overlapToFinite.opensRange := finiteOverlap_range.symm ▸ hy
        refine ⟨overlapToInfinity z, ?_⟩
        have ho : overlapToInfinity ≫ chartImmersion true = overlapToFinite ≫ chartImmersion false :=
          (colimit.w ambientDiagram (WidePushoutShape.Hom.init true)).trans
            (colimit.w ambientDiagram (WidePushoutShape.Hom.init false)).symm
        rw [← Scheme.Hom.comp_apply, ho, Scheme.Hom.comp_apply, hz]
    · cases i
      · have hy : π y ∈ D := by
          change cubicAmbientProjection (chartImmersion true y) ∈ (chartMap ℂ true).opensRange at hx
          rw [← Scheme.Hom.comp_apply, cubicAmbientProjection_chart] at hx
          change π y ∈ chartMap ℂ false ⁻¹ᵁ (chartMap ℂ (!false)).opensRange at hx
          rw [chartMap_preimage_other] at hx
          exact hx
        obtain ⟨z, hz⟩ : y ∈ overlapToInfinity.opensRange := infinityOverlap_range.symm ▸ hy
        refine ⟨overlapToFinite z, ?_⟩
        have ho : overlapToFinite ≫ chartImmersion false = overlapToInfinity ≫ chartImmersion true :=
          (colimit.w ambientDiagram (WidePushoutShape.Hom.init false)).trans
            (colimit.w ambientDiagram (WidePushoutShape.Hom.init true)).symm
        rw [← Scheme.Hom.comp_apply, ho, Scheme.Hom.comp_apply, hz]
      · exact ⟨y, rfl⟩
  · rintro _ ⟨y, rfl⟩
    change cubicAmbientProjection (chartImmersion i y) ∈ (chartMap ℂ (!i)).opensRange
    rw [← Scheme.Hom.comp_apply, cubicAmbientProjection_chart]
    exact ⟨π y, rfl⟩

/-- The two projective bundle charts are the actual inverse images of
the corresponding charts of the projective base. -/
theorem cubicAmbientProjection_isPullback (i : Bool) :
    IsPullback π (chartImmersion i) (chartMap ℂ (!i)) cubicAmbientProjection :=
  IsOpenImmersion.isPullback _ _ _ _ (cubicAmbientProjection_chart i) (chart_preimage_components i)

private theorem chartProjection_proper : IsProper π := by
  let G := gradedCoordinates chartBase
  let : Algebra chartBase (G 0) := SetLike.GradeZero.instAlgebra G
  let : IsScalarTower chartBase (G 0) (MvPolynomial (Fin 5) chartBase) := ⟨fun a b c => by
    change (a • (b : MvPolynomial (Fin 5) chartBase)) * c = a • ((b : MvPolynomial (Fin 5) chartBase) * c)
    exact smul_mul_assoc a (b : MvPolynomial (Fin 5) chartBase) c⟩
  let : Algebra.FiniteType (G 0) (MvPolynomial (Fin 5) chartBase) :=
    Algebra.FiniteType.of_restrictScalars_finiteType chartBase (G 0) _
  let e : chartBase ≃+* G 0 := RingEquiv.ofBijective (algebraMap chartBase (G 0)) (by
    constructor
    · intro a b h
      exact MvPolynomial.C_injective _ _ (congrArg Subtype.val h)
    · intro a
      have h := (totalDegree_zero_iff_isHomogeneous _).mpr a.property
      exact ⟨a.val.coeff 0, Subtype.ext (totalDegree_eq_zero_iff_eq_C.mp h).symm⟩)
  let : IsIso (Spec.map (CommRingCat.ofHom (algebraMap chartBase (G 0)))) :=
    inferInstanceAs (IsIso (Spec.map e.toCommRingCatIso.hom))
  change IsProper (Proj.toSpecZero G ≫ Spec.map (CommRingCat.ofHom (algebraMap chartBase (G 0))))
  infer_instance

instance cubicAmbientProjection_proper : IsProper cubicAmbientProjection := by
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsProper) (affineChartCover ℂ)
  intro i
  have h := (cubicAmbientProjection_isPullback !i).flip
  cases i <;>
    exact (MorphismProperty.cancel_left_of_respectsIso (@IsProper) h.isoPullback.hom _).mp
      (h.isoPullback_hom_snd.symm ▸ chartProjection_proper)

/-- The actual closed cubic divisor is proper over the complex base. -/
theorem cubicDivisor_proper (A : CubicCoefficients ℂ) :
    IsProper (cubicDivisorProjection A ≫ structureMap ℂ) := by
  unfold cubicDivisorProjection
  have : IsClosedImmersion (cubicDivisorToAmbient A) := cubicDivisorToAmbient_closed A
  infer_instance

#print axioms cubicAmbientProjection_isPullback
#print axioms cubicDivisor_proper

end

end MumfordUpstream.CubicAlgebraicBaseProjection
