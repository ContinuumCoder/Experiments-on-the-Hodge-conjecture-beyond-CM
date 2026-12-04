import MumfordUpstream.CubicAmbientAffinePatchComparison
import MumfordUpstream.CubicCompactPivotJacobian
import MumfordUpstream.ComplexHypersurfaceSmoothPoint
import MumfordUpstream.CubicWitnessCompactAnalyticDivisor

/-! The ordinary Jacobian calculation on the analytic atlas places
the corresponding native scheme point in the smooth locus. -/

namespace MumfordUpstream.CubicCompactPivotChart

open AlgebraicGeometry CategoryTheory MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicBaseProjection CubicAlgebraicDivisorGlobal
open CubicProjectiveBaseTransition CubicAmbientTopology CubicRelativePurity
open Mumford.CubicDivisorTransition
open Mumford.Cubic (ProjectivePatchIndex dehomogenizedLift hypersurfaceRing hypersurfaceInAmbient)
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.PiExponent.ProjectiveLine (structureMap)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private abbrev P (p : Fin 5) := MvPolynomial (PivotIndex p) ℂ
private abbrev g (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5) := pivotPolynomial A b p
private abbrev Z (A : CubicCoefficients ℂ) := cubicDivisorScheme A
private abbrev s (A : CubicCoefficients ℂ) := cubicDivisorProjection A ≫ structureMap ℂ

private instance (A : CubicCoefficients ℂ) : LocallyOfFinitePresentation (s A) := by
  let : IsProper (s A) := cubicDivisor_proper A
  exact (LocallyOfFinitePresentation.iff_locallyOfFiniteType (f := s A)).mpr inferInstance

private def quotientIso (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5) :
    hypersurfaceRing (g A b p) ≃ₐ[ℂ] PivotDivisorRing A b p :=
  Ideal.quotientEquivAlg _ _ (pivotFlatten p) (by
    rw [Ideal.map_span, Set.image_singleton]
    congr 2
    exact ((pivotFlatten p).apply_symm_apply _).symm)

private def chartRingIso (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5) :
    CommRingCat.of (hypersurfaceRing (g A b p)) ≅ CommRingCat.of (PivotDivisorRing A b p) :=
  (quotientIso A b p).toRingEquiv.toCommRingCatIso

private def flatChart (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5) :
    Spec (.of (hypersurfaceRing (g A b p))) ⟶ Z A :=
  Spec.map (chartRingIso A b p).inv ≫ divisorPivotChart A b p

private instance (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5) :
    IsOpenImmersion (flatChart A b p) := by
  unfold flatChart
  infer_instance

private theorem flatChart_structure (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5) :
    flatChart A b p ≫ s A = complexHypersurfaceStructure (g A b p) := by
  unfold flatChart
  rw [Category.assoc, divisorPivotChart_over, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact (quotientIso A b p).symm.commutes

private def flatPoint (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5)
    (u : ProjectivePatchIndex p → ℂ)
    (hz : eval (dehomogenizedLift p u) (cubicAnalyticChartPolynomial A b) = 0) :
    Spec (.of ℂ) ⟶ Spec (.of (hypersurfaceRing (g A b p))) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift (Ideal.span {g A b p})
    (eval (pivotCoordinates p u)) (by
      change Ideal.span {g A b p} ≤ RingHom.ker (eval (pivotCoordinates p u))
      rw [Ideal.span_le, Set.singleton_subset_iff]
      change eval (pivotCoordinates p u) (pivotPolynomial A b p) = 0
      exact (eval_pivotPolynomial A b p u).trans hz)))

private theorem smoothLocus_congr {X Y : Scheme} {f g : X ⟶ Y}
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation g] (e : f = g) :
    f.smoothLocus = g.smoothLocus := by
  subst g
  rfl

private theorem flatPoint_smooth (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5)
    (u : ProjectivePatchIndex p → ℂ)
    (hz : eval (dehomogenizedLift p u) (cubicAnalyticChartPolynomial A b) = 0)
    (hreg : ¬ ∀ i, eval (dehomogenizedLift p u) (pderiv i (cubicAnalyticChartPolynomial A b)) = 0) :
    (flatPoint A b p u hz ≫ flatChart A b p) (default : Spec (.of ℂ)) ∈ (s A).smoothLocus := by
  obtain ⟨j,hj⟩ := exists_pivotPolynomial_partial_ne_zero A b p u hz hreg
  let x := flatPoint A b p u hz (default : Spec (.of ℂ))
  have hx : x ∈ (complexHypersurfaceStructure (g A b p)).smoothLocus := by
    apply mem_hypersurfaceSmoothLocus_of_partial (g A b p) j
    change eval (pivotCoordinates p u) (pderiv j (g A b p)) ∉
      (default : Spec (.of ℂ)).asIdeal
    rwa [Scheme.default_asIdeal, Ideal.mem_bot]
  rw [← smoothLocus_congr (flatChart_structure A b p),
    ← Scheme.Hom.preimage_smoothLocus_eq (flatChart A b p) (s A)] at hx
  exact hx

private theorem flatPoint_toAmbient (A : CubicCoefficients ℂ) (b : Bool) (p : Fin 5)
    (u : ProjectivePatchIndex p → ℂ)
    (hz : eval (dehomogenizedLift p u) (cubicAnalyticChartPolynomial A b) = 0) :
    (flatPoint A b p u hz ≫ flatChart A b p) ≫ cubicDivisorToAmbient A =
      (compactAmbientPointHomeomorph (projectivePatchMap b p u)).left := by
  rw [compactAmbientPointHomeomorph_pivot]
  unfold flatChart
  simp only [Category.assoc, divisorPivotChart_toAmbient]
  have hMap : flatPoint A b p u hz ≫ Spec.map (chartRingIso A b p).inv ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {pivotEquation A b p}))) =
      Spec.map (CommRingCat.ofHom (pivotEvaluation p (pivotCoordinates p u))) := by
    unfold flatPoint
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change eval (pivotCoordinates p u) ((pivotFlatten p).symm x) = _
    rw [← eval_pivotFlatten p (pivotCoordinates p u)]
    change pivotEvaluation p (pivotCoordinates p u) (pivotFlatten p ((pivotFlatten p).symm x)) = _
    rw [AlgEquiv.apply_symm_apply]
    rfl
  rw [← Category.assoc (Spec.map (chartRingIso A b p).inv), ← Category.assoc (flatPoint A b p u hz), hMap]
  rfl

/-- Away from the analytic projective Jacobian locus, the image of the
specified complex point belongs to the actual algebraic smooth locus. -/
theorem mem_smoothLocus_of_analytic_regular (A : CubicCoefficients ℂ)
    (j : Spec (.of ℂ) ⟶ Z A) {z : CompactAmbient}
    (hz : z ∈ cubicAnalyticLocus A) (hreg : z ∉ cubicProjectiveJacobianLocus A)
    (hj : j ≫ cubicDivisorToAmbient A = (compactAmbientPointHomeomorph z).left) :
    j (default : Spec (.of ℂ)) ∈ (s A).smoothLocus := by
  classical
  have hChart : ∃ a, z ∈ (ambientAnalyticChart a).source ∧
      ¬∀ i, eval (dehomogenizedLift a.2 (modelToPatch a.2 (ambientAnalyticChart a z)))
        (pderiv i (cubicAnalyticChartPolynomial A a.1)) = 0 := by
    by_contra hNo
    apply hreg
    apply (mem_cubicProjectiveJacobianLocus A z).mpr
    intro a ha
    exact ⟨hz a ha, by by_contra h; exact hNo ⟨a,ha,h⟩⟩
  obtain ⟨⟨b,p⟩,ha,h⟩ := hChart
  let a : AmbientChartIndex := (b,p)
  let u := modelToPatch p (ambientAnalyticChart a z)
  have hP : projectivePatchMap b p u = z := by
    change ambientChartParametrization a (ambientAnalyticChart a z) = z
    rw [← ambientAnalyticChart_symm_apply]
    exact (ambientAnalyticChart a).left_inv ha
  have hz₀ : eval (dehomogenizedLift p u) (cubicAnalyticChartPolynomial A b) = 0 := hz a ha
  have he := flatPoint_toAmbient A b p u hz₀
  rw [hP, ← hj] at he
  let : IsClosedImmersion (cubicDivisorToAmbient A) := cubicDivisorToAmbient_closed A
  rw [← (cancel_mono (cubicDivisorToAmbient A)).mp he]
  exact flatPoint_smooth A b p u hz₀ h

#print axioms mem_smoothLocus_of_analytic_regular

end
end MumfordUpstream.CubicCompactPivotChart
