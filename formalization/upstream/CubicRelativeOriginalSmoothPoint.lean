import MumfordUpstream.CubicRelativePivotScheme
import MumfordUpstream.CubicCompactPivotRegularLocus

/-! Analytic regularity of the geometric fibre implies relative smoothness for the actual compact cubic equation. -/

namespace MumfordUpstream.CubicWitnessFiniteAffineAmbient

open AlgebraicGeometry CategoryTheory MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAlgebraicDivisorGlobal CubicCompactPivotChart CubicProjectiveBaseTransition
open CubicAmbientTopology CubicRelativePurity Mumford.CubicDivisorTransition
open Mumford.Cubic (ProjectivePatchIndex dehomogenizedLift hypersurfaceInAmbient hypersurfaceRing)
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.SheafCohomology.Projective.SpaceChart.MvPolynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {R : Type} [CommRing R] [Algebra ℂ R] [Nontrivial R] [IsNoetherianRing R]

def relativeOriginalCubicStructure {A : CubicCoefficients R} (C₀ : RelativeClosedCubic A) : C₀.scheme ⟶ Spec (.of R) :=
  C₀.inclusion ≫ cubicRelativeAmbientProjection R

instance {A : CubicCoefficients R} (C₀ : RelativeClosedCubic A) : LocallyOfFinitePresentation (relativeOriginalCubicStructure C₀) := by
  let : IsClosedImmersion C₀.inclusion := C₀.closed
  have hf : LocallyOfFiniteType (C₀.inclusion ≫ cubicRelativeAmbientProjection R) := inferInstance
  exact (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := relativeOriginalCubicStructure C₀)).mpr hf

private abbrev specMap {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) := Spec.map (CommRingCat.ofHom f)

private theorem smoothLocus_congr {X Y : Scheme.{0}} {f g : X ⟶ Y}
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation g] (h : f = g) :
    f.smoothLocus = g.smoothLocus := by
  subst g
  rfl

private theorem relativePivotComplexPoint (b : Bool) (p : Fin 5) (u : ProjectivePatchIndex p → ℂ) :
    specMap (eval (pivotCoordinates p u)) ≫ relativePivotAmbientToChart (R := ℂ) p ≫ chartImmersion b =
      (compactAmbientPointHomeomorph (projectivePatchMap b p u)).left := by
  let v := pivotCoordinates p u
  let E := (relativePivotReadout (R := ℂ) p).toCommRingCatIso.hom
  let Q := (chartRingEquiv chartBase p).toCommRingCatIso.hom
  let i := Proj.awayι (gradedCoordinates chartBase) (X p) (X_mem_homogeneousSubmodule_one chartBase p) one_pos
  have hA : ambientPivotChart b p = Spec.map Q ≫ i ≫ chartImmersion b := rfl
  have hP : relativePivotAmbientToChart (R := ℂ) p = Spec.map E ≫ i := rfl
  have hRing : E ≫ CommRingCat.ofHom (eval v) = Q ≫ CommRingCat.ofHom (pivotEvaluation p v) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    let a := chartRingEquiv chartBase p y
    have h := RingHom.congr_fun (eval_pivotFlatten p v) ((pivotFlatten p).symm a)
    change pivotEvaluation p v (pivotFlatten p ((pivotFlatten p).symm a)) = eval v ((pivotFlatten p).symm a) at h
    rw [AlgEquiv.apply_symm_apply] at h
    exact h.symm
  have hΦ : (compactAmbientPointHomeomorph (projectivePatchMap b p u)).left =
      specMap (pivotEvaluation p v) ≫ ambientPivotChart b p := compactAmbientPointHomeomorph_pivot b p u
  rw [hΦ,hP,hA]
  simp only [← Category.assoc,← Spec.map_comp]
  exact congrArg (fun a => (Spec.map a ≫ i) ≫ chartImmersion b) hRing

theorem relativeOriginalCubic_smooth_at_regular_point {A : CubicCoefficients R} (C₀ : RelativeClosedCubic A)
    (e : R →ₐ[ℂ] ℂ) (r : Spec (.of ℂ) ⟶ C₀.scheme) {z : CompactAmbient}
    (hz : z ∈ cubicAnalyticLocus (A.map e.toRingHom)) (hreg : z ∉ cubicProjectiveJacobianLocus (A.map e.toRingHom))
    (hr : r ≫ C₀.inclusion = (compactAmbientPointHomeomorph z).left ≫ cubicComplexAmbientFibre e) :
    r (IsLocalRing.closedPoint ℂ) ∈ (relativeOriginalCubicStructure C₀).smoothLocus := by
  classical
  let A₀ := A.map e.toRingHom
  have hChart : ∃ a, z ∈ (ambientAnalyticChart a).source ∧
      ¬ ∀ i, eval (dehomogenizedLift a.2 (modelToPatch a.2 (ambientAnalyticChart a z)))
        (pderiv i (cubicAnalyticChartPolynomial A₀ a.1)) = 0 := by
    by_contra hNo
    apply hreg
    apply (mem_cubicProjectiveJacobianLocus A₀ z).mpr
    intro a ha
    exact ⟨hz a ha, by by_contra h; exact hNo ⟨a,ha,h⟩⟩
  obtain ⟨⟨b,p⟩,ha,h⟩ := hChart
  let a : AmbientChartIndex := (b,p)
  let u := modelToPatch p (ambientAnalyticChart a z)
  have hP : projectivePatchMap b p u = z := by
    change ambientChartParametrization a (ambientAnalyticChart a z) = z
    rw [← ambientAnalyticChart_symm_apply]
    exact (ambientAnalyticChart a).left_inv ha
  have hz₀ : eval (dehomogenizedLift p u) (cubicAnalyticChartPolynomial A₀ b) = 0 := hz a ha
  obtain ⟨j,hj⟩ := exists_pivotPolynomial_partial_ne_zero A₀ b p u hz₀ h
  let G := relativePivotPolynomial A b p
  let ψ := (eval (pivotCoordinates p u)).comp (MvPolynomial.map e.toRingHom)
  have hG : MvPolynomial.map e.toRingHom G = pivotPolynomial A₀ b p :=
    (relativePivotPolynomial_specializes e.toRingHom A b p).trans (relativePivotPolynomial_complex A₀ b p)
  have hψ : ψ G = 0 := by
    change eval (pivotCoordinates p u) (MvPolynomial.map e.toRingHom G) = 0
    rw [hG,eval_pivotPolynomial]
    exact hz₀
  have hI : Ideal.span {G} ≤ RingHom.ker ψ := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hψ)
  let χ : hypersurfaceRing G →+* ℂ := Ideal.Quotient.lift (Ideal.span {G}) ψ (fun _ h => hI h)
  let x := specMap χ
  let c := relativePivotDivisorToChart A b p ≫ C₀.chart b
  have hx : x ≫ c = r := by
    let : IsClosedImmersion C₀.inclusion := C₀.closed
    apply (cancel_mono C₀.inclusion).mp
    have hA := (relativeClosedCubic_pivot_isPullback C₀ b p).w
    have hψ' : x ≫ hypersurfaceInAmbient G = specMap (eval (pivotCoordinates p u)) ≫
        specMap (MvPolynomial.map e.toRingHom) := by
      unfold x hypersurfaceInAmbient
      rw [← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp]
      rfl
    calc
      (x ≫ c) ≫ C₀.inclusion = (x ≫ hypersurfaceInAmbient G) ≫ relativePivotAmbientToChart p ≫ cubicRelativeChartEmbedding R b := by
        rw [Category.assoc,← hA,Category.assoc]
      _ = specMap (eval (pivotCoordinates p u)) ≫ relativePivotAmbientToChart (R := ℂ) p ≫
          chartImmersion b ≫ cubicComplexAmbientFibre e := by
        rw [hψ',Category.assoc,← Category.assoc (specMap (MvPolynomial.map e.toRingHom)),
          ← relativePivotAmbientToChart_natural e.toRingHom p,Category.assoc,
          cubicComplexAmbientFibre_chart]
      _ = r ≫ C₀.inclusion := by
        simp only [← Category.assoc]
        rw [Category.assoc (specMap (eval (pivotCoordinates p u))),relativePivotComplexPoint,hP,hr]
  have hLoc : x (IsLocalRing.closedPoint ℂ) ∈ (relativeHypersurfaceStructure G).smoothLocus := by
    apply relativeHypersurface_mem_smoothLocus_of_partial G j
    change χ (Ideal.Quotient.mk _ (pderiv j G)) ∉ IsLocalRing.maximalIdeal ℂ
    rw [IsLocalRing.maximalIdeal_eq_bot,Ideal.mem_bot]
    change eval (pivotCoordinates p u) (MvPolynomial.map e.toRingHom (pderiv j G)) ≠ 0
    rwa [← pderiv_map,hG]
  have hBase : c ≫ relativeOriginalCubicStructure C₀ = relativeHypersurfaceStructure G := by
    unfold relativeOriginalCubicStructure
    rw [← Category.assoc,← (relativeClosedCubic_pivot_isPullback C₀ b p).w,Category.assoc,
      Category.assoc,cubicRelativeChartEmbedding_over,
      relativePivotAmbientToChart_over,relativeHypersurfaceInAmbient_over]
  let : IsOpenImmersion (C₀.chart b) := MorphismProperty.of_isPullback (C₀.chart_pullback b).flip inferInstance
  let : IsOpenImmersion c := inferInstanceAs (IsOpenImmersion (relativePivotDivisorToChart A b p ≫ C₀.chart b))
  have hSmooth : (x ≫ c) (IsLocalRing.closedPoint ℂ) ∈ (relativeOriginalCubicStructure C₀).smoothLocus := by
    change x (IsLocalRing.closedPoint ℂ) ∈ c ⁻¹ᵁ (relativeOriginalCubicStructure C₀).smoothLocus
    rw [Scheme.Hom.preimage_smoothLocus_eq,smoothLocus_congr hBase]
    exact hLoc
  rwa [hx] at hSmooth

#print axioms relativeOriginalCubic_smooth_at_regular_point

end
end MumfordUpstream.CubicWitnessFiniteAffineAmbient
