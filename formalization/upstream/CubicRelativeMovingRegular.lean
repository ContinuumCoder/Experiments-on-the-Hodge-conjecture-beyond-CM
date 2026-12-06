import MumfordUpstream.CubicCertifiedCorrectedModification
import MumfordUpstream.CubicRelativeOriginalSmoothPoint
import MumfordUpstream.CubicFamilyAlgebraicAnalytic
import MumfordUpstream.CubicMovingAmbientChart

/-! The smoothness comparison away from the prescribed sections is uniform in the certified configurations. -/

namespace MumfordUpstream.CubicAmbientTopology

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open CubicAlgebraicAmbient CubicAlgebraicFormsModel CubicAlgebraicDivisorGlobal CubicRelativePurity
open Mumford.Cubic Mumford.Cubic.Toric Mumford.CubicPlaneConfiguration Mumford.CubicDivisorTransition
open MumfordUpstream.CubicWitnessFiniteAffineAmbient
open OAI.AlgebraicGeometry.ComplexPoints.Analytic.SchemePointHomeomorphs

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "R" => CertifiedFrameRing

private abbrev A := framedCoefficients.map frameToCertified
private abbrev η (q : CertifiedCubicPlaneParameter) := certifiedFrameEvalAlg q
private abbrev point (q : CertifiedCubicPlaneParameter) := Spec.map (CommRingCat.ofHom (η q).toRingHom)

theorem certifiedRelativeCoefficients_specialize (q : CertifiedCubicPlaneParameter) :
    A.map (η q).toRingHom = coefficients q.val.rows q.val.2 := by
  have h : (fun a : FrameChart => η q (frameToCertified a)) = certifiedFramePoint q :=
    funext (certifiedFrameEval_frameToCertified q)
  change framedCoefficients.map (fun a : FrameChart => η q (frameToCertified a)) = _
  rw [h, (certifiedFramePoint_geometry q 0).1]

theorem movingSection_algebraic (P : PlaneRows ℂ) (l : ℂ) (j : Fin 2) :
    (compactAmbientPointHomeomorph (movingSectionAmbientPoint P l j)).left =
      cubicComplexSection (actualFramedCenter P l j) := by
  let v := actualFramedCenter P l j
  let p := witnessFiniteAmbientEvaluation v
  have h : (witnessFiniteAmbientAnalyticPatch p).val = movingSectionAmbientPoint P l j := by
    rw [witnessFiniteAmbientAnalyticPatch_eval, movingSectionAmbientPoint, movingSectionChart,add_zero]
    change projectivePatchMap false (0 : Fin 5) (witnessToFinitePatch v) =
      projectivePatchMap false (0 : Fin 5) ((modelToPatch 0) (witnessAffineToAmbientModel v))
    rw [witnessAffineToAmbientModel,ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.apply_symm_apply]
  rw [← h, compactAmbientPointHomeomorph_witnessAffine]
  change p.left ≫ witnessFiniteAmbientOpenOver.left = _
  rw [show witnessFiniteAmbientOpenOver.left = witnessFiniteAffineEmbedding from witnessFiniteAmbientAffineIso_embedding]
  rfl

local instance : IsNoetherianRing R := by
  let : Algebra.FiniteType ℂ R := certifiedFrameRing_finiteType
  exact Algebra.FiniteType.isNoetherianRing ℂ R

/-- If the geometric cubic has no singularities outside the two marked
sections, the original relative cubic is smooth at all its other points. -/
theorem relativeOriginalCubic_smooth_off_movingSections (C₀ : RelativeClosedCubic A) (q : CertifiedCubicPlaneParameter)
    (H : cubicProjectiveJacobianLocus (coefficients q.val.rows q.val.2) ⊆ Set.range (movingSectionAmbientPoint q.val.rows q.val.2))
    (r : Spec (.of ℂ) ⟶ C₀.scheme) (hr : r ≫ relativeOriginalCubicStructure C₀ = point q)
    (hOut : ∀ j : Fin 2, (r ≫ C₀.inclusion) (IsLocalRing.closedPoint ℂ) ∉ Set.range (cubicRelativeSection (certifiedRelativeCenter j))) :
    r (IsLocalRing.closedPoint ℂ) ∈ (relativeOriginalCubicStructure C₀).smoothLocus := by
  let E := cubicComplexAmbientFibre (η q)
  obtain ⟨ι,K⟩ := cubicRelativeDivisor_fibre (η q) C₀
  let B := A.map (η q).toRingHom
  let d := cubicDivisorToAmbient B
  have K₁ := K.paste_vert (cubicComplexAmbientFibre_isPullback (η q))
  let r₀ := K₁.lift r (𝟙 (Spec (.of ℂ))) (by simpa only [Category.id_comp,relativeOriginalCubicStructure] using hr)
  have hr₀ : r₀ ≫ ι = r := K₁.lift_fst _ _ _
  have hBase : r₀ ≫ d ≫ cubicAmbientToComplex = 𝟙 _ := K₁.lift_snd _ _ _
  have hE : (r₀ ≫ d) ≫ E = r ≫ C₀.inclusion := by
    rw [Category.assoc,← K.w,← Category.assoc,hr₀]
  let y : schemeComplexPoints (cubicFamilyAlgebraicOver B) := Over.homMk r₀ (by
    change r₀ ≫ d ≫ (CubicAlgebraicBaseProjection.cubicAmbientProjection ≫ OAI.PiExponent.ProjectiveLine.structureMap ℂ) = 𝟙 _
    rw [← cubicAmbient_structure_eq]
    exact hBase)
  let z := compactAmbientPointHomeomorph.symm (schemeComplexPoints.map (cubicFamilyAlgebraicInclusion B) y)
  have hz' : compactAmbientPointHomeomorph z = schemeComplexPoints.map (cubicFamilyAlgebraicInclusion B) y :=
    compactAmbientPointHomeomorph.apply_symm_apply _
  have hz : z ∈ cubicAnalyticLocus B := (compactAmbientPointHomeomorph_mem_movingCubic B z).mp ⟨y,hz'.symm⟩
  have hzAl : (compactAmbientPointHomeomorph z).left = r₀ ≫ d := congrArg Over.Hom.left hz'
  have hn : z ∉ cubicProjectiveJacobianLocus B := by
    intro h
    have hB : B = coefficients q.val.rows q.val.2 := certifiedRelativeCoefficients_specialize q
    rw [hB] at h
    obtain ⟨j,hj⟩ := H h
    let cp : ↥(Spec (.of ℂ)) := IsLocalRing.closedPoint ℂ
    apply hOut j
    refine ⟨point q cp,?_⟩
    change (point q ≫ cubicRelativeSection (certifiedRelativeCenter j)) cp = (r ≫ C₀.inclusion) cp
    have hSec := (cubicComplexAmbientFibre_section (η q) (certifiedRelativeCenter j)).w
    rw [hSec,← hE,← hzAl,← hj,movingSection_algebraic]
    rw [show η q ∘ certifiedRelativeCenter j = actualFramedCenter q.val.rows q.val.2 j from
      certifiedRelativeCenter_specializes q j]
  exact relativeOriginalCubic_smooth_at_regular_point C₀ (η q) r hz hn
    (hE.symm.trans (congrArg (· ≫ E) hzAl.symm))

#print axioms relativeOriginalCubic_smooth_off_movingSections
#print axioms certifiedRelativeCoefficients_specialize
#print axioms movingSection_algebraic

end
end MumfordUpstream.CubicAmbientTopology
