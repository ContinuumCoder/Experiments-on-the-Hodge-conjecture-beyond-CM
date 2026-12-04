import Mathlib.AlgebraicGeometry.Noetherian
import MumfordUpstream.CubicWitnessClosedCenter
import OAI.AlgebraicGeometry.NumericalDimension.ProjectiveCurves

/-! The two projective charts of the compact cubic ambient scheme share a dense
integral open subscheme. -/

namespace MumfordUpstream.CubicAlgebraicAmbient

open AlgebraicGeometry CategoryTheory MvPolynomial
open CubicAlgebraicFormsModel CubicProjectiveBaseTransition CubicWitnessFiniteAffineAmbient

attribute [local instance] MvPolynomial.gradedAlgebra

theorem coordinateProj_integral (R : Type) [CommRing R] [IsDomain R] :
    IsIntegral (Proj (gradedCoordinates R)) := by
  apply OAI.NumericalDimensionOneCurveAux.proj_integral
  intro h
  have hx : X (0 : Fin 5) ∈ HomogeneousIdeal.irrelevant (gradedCoordinates R) :=
    HomogeneousIdeal.mem_irrelevant_of_mem (gradedCoordinates R) (Nat.zero_lt_succ 0)
      (MvPolynomial.isHomogeneous_X R 0)
  rw [h] at hx
  change X (0 : Fin 5) ∈ (⊥ : HomogeneousIdeal (gradedCoordinates R)).toIdeal at hx
  rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at hx
  exact X_ne_zero (0 : Fin 5) hx

private theorem exists_chart_eq (x : cubicAmbientScheme) :
    ∃ (j : Bool) (y : affineBaseModel), chartImmersion j y = x :=
  witnessAmbientBaseCover.exists_eq x

private theorem overlapToChart_dense (j : Bool) : DenseRange (overlapToChart j) := by
  let : IsIntegral affineBaseModel := coordinateProj_integral chartBase
  let : IsIntegral puncturedBaseModel := coordinateProj_integral overlapBase
  let : IsOpenImmersion (overlapToChart j) := by
    cases j
    · exact overlapToFinite_open
    · exact overlapToInfinity_open
  exact (overlapToChart j).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)

/-- The common punctured-base chart is dense in the compact ambient scheme. -/
theorem overlapImmersion_dense : DenseRange overlapImmersion := by
  intro x
  obtain ⟨j, y, rfl⟩ := exists_chart_eq x
  have h := mem_closure_image (chartImmersion j).continuous.continuousAt
    (overlapToChart_dense j y)
  rw [← Set.range_comp] at h
  change chartImmersion j y ∈ closure (Set.range (overlapToChart j ≫ chartImmersion j)) at h
  rwa [ambientChartOverlap_comm] at h

private theorem ambient_irreducible : IrreducibleSpace cubicAmbientScheme := by
  let : IsIntegral puncturedBaseModel := coordinateProj_integral overlapBase
  have h := (IrreducibleSpace.isIrreducible_univ puncturedBaseModel).image
    overlapImmersion overlapImmersion.continuous.continuousOn
  rw [Set.image_univ] at h
  have h' := h.closure
  rw [overlapImmersion_dense.closure_eq] at h'
  exact (irreducibleSpace_def _).mpr h'

private theorem ambient_reduced : IsReduced cubicAmbientScheme := by
  let : IsIntegral affineBaseModel := coordinateProj_integral chartBase
  let (x : cubicAmbientScheme) : _root_.IsReduced (cubicAmbientScheme.presheaf.stalk x) := by
    obtain ⟨j, y, rfl⟩ := exists_chart_eq x
    let e := asIso ((chartImmersion j).stalkMap y)
    exact isReduced_of_injective e.commRingCatIsoToRingEquiv e.commRingCatIsoToRingEquiv.injective
  exact isReduced_of_isReduced_stalk _

instance cubicAmbientScheme_isIntegral : IsIntegral cubicAmbientScheme := by
  let := ambient_irreducible
  let := ambient_reduced
  exact isIntegral_of_irreducibleSpace_of_isReduced _

instance cubicAmbientScheme_isLocallyNoetherian : IsLocallyNoetherian cubicAmbientScheme :=
  LocallyOfFiniteType.isLocallyNoetherian cubicAmbientToComplex

end MumfordUpstream.CubicAlgebraicAmbient
