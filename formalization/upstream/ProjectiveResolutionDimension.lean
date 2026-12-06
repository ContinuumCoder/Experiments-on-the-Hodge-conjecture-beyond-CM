import MumfordUpstream.SurjectiveComplexPoints
import OAI.AlgebraicGeometry.Cycles.Functoriality.BirationalDegree
import OAI.AlgebraicGeometry.Betti.AffineDimension
import OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective

/-! A projective resolution realizes the actual transcendence degree
and covers the complex points of its target. -/

namespace MumfordUpstream.ProjectiveResolutionDimension

open AlgebraicGeometry CategoryTheory Set Cardinal
open OAI.AlgebraicGeometry.Cycles.Functoriality
open OAI.AlgebraicGeometry.Foundations.Scheme
open OAI.AlgebraicGeometry.Foundations.Scheme.IntegralProjective
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open SurjectiveComplexPoints

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private abbrev CS := Over ProjectiveSpace.complexBase

theorem schemeDimension_eq_of_birational {T : CS} [IsIntegral T.left] {D : IntegralProjectiveVariety}
    (r : D.toOver ⟶ T) (e : D.carrier.PartialIso T.left)
    (he : e.source.ι ≫ r.left = e.iso.hom ≫ e.target.ι) :
    D.complexDimension = TranscendenceDimension.schemeTranscendenceDimension T.hom := by
  let _ : IsIntegral D.toOver.left := D.property
  have hη := BirationalDegree.Construction.genericPoint_of_partialIso r.left e he
  have hDeg := BirationalDegree.Construction.residueDegree_of_partialIso r.left e he
  let s := T.hom
  let _ := FunctionFieldScalar.functionFieldScalarAlgebra s
  let _ := FunctionFieldScalar.functionFieldScalarAlgebra (r.left ≫ s)
  let _ := (FunctionFields.Construction.genericFieldMap r.left hη).hom.toAlgebra
  let _ : IsScalarTower ℂ T.left.functionField D.toOver.left.functionField :=
    IsScalarTower.of_algHom (FunctionFields.Construction.genericFieldAlgHom r.left hη s)
  have hRank := ResidueDegree.Construction.genericFieldMap_finrank_eq_residueDegree r.left hη
  let _ : Module.Finite T.left.functionField D.toOver.left.functionField :=
    Module.finite_of_finrank_pos (hRank.symm ▸ (hDeg.symm ▸ Nat.zero_lt_one))
  let _ : Algebra.IsAlgebraic T.left.functionField D.toOver.left.functionField := inferInstance
  have h := trdeg_add_eq ℂ T.left.functionField (A := D.toOver.left.functionField)
  have h₀ : Algebra.trdeg T.left.functionField D.toOver.left.functionField = 0 := trdeg_eq_zero
  rw [h₀, add_zero] at h
  rw [D.complexDimension_eq_transcendenceDimension]
  change TranscendenceDimension.schemeTranscendenceDimension D.toOver.hom =
    TranscendenceDimension.schemeTranscendenceDimension s
  rw [← r.w]
  exact congrArg Cardinal.toNat h.symm

theorem schemeComplexPoints_map_surjective_of_properPartialIso
    {T : CS} {D : IntegralProjectiveVariety} (r : D.toOver ⟶ T) [IsProper r.left]
    (e : D.carrier.PartialIso T.left) (he : e.source.ι ≫ r.left = e.iso.hom ≫ e.target.ι) :
    Function.Surjective (schemeComplexPoints.map r) := by
  apply schemeComplexPoints_map_surjective_of_denseRange r
  refine e.dense_target.mono ?_
  intro z hz
  let y : e.target := ⟨z,hz⟩
  refine ⟨e.source.ι (e.iso.inv y), ?_⟩
  change (e.source.ι ≫ r.left) (e.iso.inv y) = z
  rw [he]
  exact congrArg (fun q : e.target.toScheme ⟶ e.target.toScheme => e.target.ι (q y)) e.iso.inv_hom_id

#print axioms schemeDimension_eq_of_birational
#print axioms schemeComplexPoints_map_surjective_of_properPartialIso

end

end MumfordUpstream.ProjectiveResolutionDimension
