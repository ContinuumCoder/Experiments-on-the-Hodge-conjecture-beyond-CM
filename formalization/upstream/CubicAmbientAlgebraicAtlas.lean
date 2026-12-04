import MumfordUpstream.CubicAmbientAffinePatchComparison
import MumfordUpstream.CubicCompactPivotJacobian
import MumfordUpstream.CubicAmbientScrollPresentation

/-! The complex analytic coordinates of the ambient manifold are
induced by its actual polynomial affine scheme charts. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Set Topology MvPolynomial AlgebraicGeometry
open Mumford.Cubic
open MumfordUpstream.CubicAlgebraicAmbient MumfordUpstream.CubicCompactPivotChart
open MumfordUpstream.CubicRelativePurity
open OAI.AlgebraicGeometry.Foundations.Scheme.AffineComplexPoints
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs
open OAI.AlgebraicGeometry.Foundations.Scheme

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

private def pivotIndexToPatch (p : Fin 5) : PivotIndex p → ProjectivePatchIndex p
  | none => baseCoord p
  | some j => ⟨j.val.succ,fun h => j.property (Fin.succ_injective _ h)⟩

private theorem pivotIndexToPatch_bijective (p : Fin 5) : Function.Bijective (pivotIndexToPatch p) := by
  constructor
  · rintro (_ | i) (_ | j) h
    · rfl
    · have hz := congrArg Subtype.val h
      change (0 : Fin 6) = j.val.succ at hz
      exact (Fin.succ_ne_zero j.val hz.symm).elim
    · have hz := congrArg Subtype.val h
      change i.val.succ = (0 : Fin 6) at hz
      exact (Fin.succ_ne_zero i.val hz).elim
    · exact congrArg some (Subtype.ext (Fin.succ_injective _ (congrArg Subtype.val h)))
  · rintro ⟨i,hi⟩
    refine Fin.cases ?_ (fun j => ?_) i hi
    · exact fun h => ⟨none,Subtype.ext rfl⟩
    · intro h
      exact ⟨some ⟨j,fun e => h (congrArg Fin.succ e)⟩,Subtype.ext rfl⟩

def pivotCoordinatesEquiv (p : Fin 5) : (ProjectivePatchIndex p → ℂ) ≃L[ℂ] (PivotIndex p → ℂ) :=
  let e := Equiv.ofBijective (pivotIndexToPatch p) (pivotIndexToPatch_bijective p)
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => x ∘ e
      invFun := fun z => z ∘ e.symm
      left_inv := fun x => funext fun i => by simp
      right_inv := fun z => funext fun i => by simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem pivotCoordinatesEquiv_apply (p : Fin 5) (u : ProjectivePatchIndex p → ℂ) :
    pivotCoordinatesEquiv p u = pivotCoordinates p u := by
  funext i
  cases i <;> rfl

def ambientPivotAffineOver (b : Bool) (p : Fin 5) :
    affineSchemeOver ℂ (MvPolynomial (PivotIndex p) ℂ) ⟶ compactAmbientSchemeOver :=
  Over.homMk (Spec.map (CommRingCat.ofHom (pivotFlatten p).symm.toRingHom) ≫ ambientPivotChart b p) (by
    change (Spec.map (CommRingCat.ofHom (pivotFlatten p).symm.toRingHom) ≫ ambientPivotChart b p) ≫
      compactAmbientSchemeOver.hom = Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (PivotIndex p) ℂ)))
    have h : ambientPivotChart b p ≫ compactAmbientSchemeOver.hom =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (PivotRing p))) := ambientPivotChart_over b p
    rw [Category.assoc,h,← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact (pivotFlatten p).symm.commutes)

instance ambientPivotAffineOver_open (b : Bool) (p : Fin 5) :
    IsOpenImmersion (ambientPivotAffineOver b p).left := by
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom (pivotFlatten p).symm.toRingHom) ≫ ambientPivotChart b p)
  change IsOpenImmersion (Spec.map (pivotFlatten p).toRingEquiv.toCommRingCatIso.inv ≫ ambientPivotChart b p)
  infer_instance

theorem ambientPivotAffineOver_point (b : Bool) (p : Fin 5) (u : ProjectivePatchIndex p → ℂ) :
    schemeComplexPoints.map (ambientPivotAffineOver b p)
      (affineSchemePointHomeomorph (MvPolynomial (PivotIndex p) ℂ) (aeval (pivotCoordinatesEquiv p u))) =
      compactAmbientPointHomeomorph (projectivePatchMap b p u) := by
  apply Over.OverMorphism.ext
  rw [MumfordUpstream.CubicAlgebraicAmbient.compactAmbientPointHomeomorph_pivot,pivotCoordinatesEquiv_apply]
  change Spec.map (CommRingCat.ofHom (eval (pivotCoordinates p u))) ≫
      (Spec.map (CommRingCat.ofHom (pivotFlatten p).symm.toRingHom) ≫ ambientPivotChart b p) =
    Spec.map (CommRingCat.ofHom (pivotEvaluation p (pivotCoordinates p u))) ≫ ambientPivotChart b p
  rw [← Category.assoc,← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  have h := congrArg ((·.comp (pivotFlatten p).symm.toRingHom)) (eval_pivotFlatten p (pivotCoordinates p u))
  have he : (pivotFlatten p).toRingHom.comp (pivotFlatten p).symm.toRingHom = RingHom.id (PivotRing p) := by
    apply RingHom.ext
    exact (pivotFlatten p).apply_symm_apply
  rw [RingHom.comp_assoc,he,RingHom.comp_id] at h
  exact h.symm

#print axioms ambientPivotAffineOver_open
#print axioms ambientPivotAffineOver_point

end
end MumfordUpstream.CubicAmbientTopology
