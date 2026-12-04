import MumfordUpstream.CubicAmbientAnalyticSign
import MumfordUpstream.CubicAmbientSeparation
import MumfordUpstream.CubicCertifiedNeighborhood
import MumfordUpstream.CubicProjectiveRegularChart
import Mumford.DeligneIntersectionNaturality

/-! The compact moving cubic and its regular open carry the rational
Deligne complex and the action induced by the actual covering involution. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Set TopologicalSpace
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.DeligneIntersectionComplex
open Mumford.CubicDivisorTransition (CubicCoefficients)
open MumfordUpstream.CubicProjectiveTopology MumfordUpstream.CubicRelativePurity MumfordUpstream.CubicAmbientSeparation
open OAI.AlgebraicGeometry.Foundations.Scheme.ProjectiveCoordinatesIn.Algebraic.ProjectiveCoordinates

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

local instance : T2Space CompactAmbient := compactAmbient_t2Space

private theorem cubicHomogeneousEquation_sign (A : CubicCoefficients ℂ) (b : Bool) (h : ℂ) (v : Fibre) :
    cubicHomogeneousEquation A b h (signVector v) = cubicHomogeneousEquation A b h v := by
  cases b <;> simp [cubicHomogeneousEquation, Mumford.CubicDivisorTransition.finiteEquation,
    Mumford.CubicDivisorTransition.infinityEquation, signVector]

theorem cubicAnalyticEquation_modelSign (A : CubicCoefficients ℂ) (a : AmbientChartIndex) (x : AmbientModel) :
    cubicAnalyticEquation A a (modelSign a x) = fibreSignCoefficient a.2 ^ 3 * cubicAnalyticEquation A a x := by
  rcases a with ⟨b,p⟩
  rw [cubicAnalyticEquation_eq_homogeneous, cubicAnalyticEquation_eq_homogeneous]
  unfold modelSign
  rw [ContinuousLinearEquiv.apply_symm_apply, patchSign_base, patchSign_normalized,
    cubicHomogeneousEquation_smul, cubicHomogeneousEquation_sign]

theorem ambientSign_mem_cubicAnalyticLocus_iff (A : CubicCoefficients ℂ) (x : CompactAmbient) :
    ambientSignHomeomorphism x ∈ cubicAnalyticLocus A ↔ x ∈ cubicAnalyticLocus A := by
  obtain ⟨a,ha⟩ := ambientAnalyticCharts_cover x
  rw [ambientAnalyticChart_source] at ha
  obtain ⟨v,rfl⟩ := ha
  rw [ambientSignHomeomorphism_chart, cubicAnalyticLocus_chart, cubicAnalyticLocus_chart,
    cubicAnalyticEquation_modelSign, mul_eq_zero, or_iff_right]
  exact pow_ne_zero _ (fibreSignCoefficient_ne_zero _)

/-- The sign fixes both moving sections as actual projective points. -/
theorem ambientSign_movingSection (P : PlaneRows ℂ) (lamValue : ℂ) (j : Fin 2) :
    ambientSignHomeomorphism (movingSectionAmbientPoint P lamValue j) = movingSectionAmbientPoint P lamValue j := by
  rw [movingSectionAmbientPoint, ambientSignHomeomorphism_chart, movingSectionChart, add_zero]
  congr 1
  let x := actualFramedCenter P lamValue j
  have hz : x 4 = 0 := by fin_cases j <;> rfl
  change (modelToPatch 0).symm (patchSign 0 ((modelToPatch 0) ((modelToPatch 0).symm (witnessToFinitePatch x)))) =
    (modelToPatch 0).symm (witnessToFinitePatch x)
  rw [ContinuousLinearEquiv.apply_symm_apply]
  refine congrArg (modelToPatch 0).symm ?_
  funext k
  obtain ⟨k,hk⟩ := k
  fin_cases k
  · change 1 * x 0 = x 0
    exact one_mul _
  · exact False.elim (hk rfl)
  · change (fibreSignCoefficient 0 * fibreSignCoefficient 1) * x 1 = x 1
    simp [fibreSignCoefficient]
  · change (fibreSignCoefficient 0 * fibreSignCoefficient 2) * x 2 = x 2
    simp [fibreSignCoefficient]
  · change (fibreSignCoefficient 0 * fibreSignCoefficient 3) * x 3 = x 3
    simp [fibreSignCoefficient]
  · change (fibreSignCoefficient 0 * fibreSignCoefficient 4) * x 4 = x 4
    rw [hz, mul_zero]

abbrev CubicFamilyFibre (q : CubicPlaneParameter) := ↥(cubicAnalyticLocus (coefficients q.rows q.2))

abbrev cubicFamilyTop (q : CubicPlaneParameter) : TopCat.{0} := TopCat.of (CubicFamilyFibre q)

def cubicFamilyFibreInvolution (q : CubicPlaneParameter) : CubicFamilyFibre q ≃ₜ CubicFamilyFibre q :=
  ambientSignHomeomorphism.subtype fun x => (ambientSign_mem_cubicAnalyticLocus_iff _ x).symm

def cubicFamilyOpen (q : CubicPlaneParameter) : Opens (cubicFamilyTop q) :=
  ⟨((Subtype.val : CubicFamilyFibre q → CompactAmbient) ⁻¹' range (movingSectionAmbientPoint q.rows q.2))ᶜ,
    ((finite_range (movingSectionAmbientPoint q.rows q.2)).isClosed.preimage continuous_subtype_val).isOpen_compl⟩

def cubicFamilyOpenInclusion (q : CubicPlaneParameter) :
    (Opens.toTopCat (cubicFamilyTop q)).obj (cubicFamilyOpen q) ⟶ cubicFamilyTop q :=
  (cubicFamilyOpen q).inclusion'

theorem cubicFamilyOpenInclusion_isOpenEmbedding (q : CubicPlaneParameter) :
    Topology.IsOpenEmbedding (cubicFamilyOpenInclusion q) := (cubicFamilyOpen q).isOpenEmbedding

def cubicFamilyOpenInvolution (q : CubicPlaneParameter) : cubicFamilyOpen q ≃ₜ cubicFamilyOpen q :=
  (cubicFamilyFibreInvolution q).subtype fun x => by
    change x.val ∉ range (movingSectionAmbientPoint q.rows q.2) ↔
      ambientSignHomeomorphism x.val ∉ range (movingSectionAmbientPoint q.rows q.2)
    apply not_congr
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨j, (ambientSign_movingSection q.rows q.2 j).symm.trans (congrArg ambientSignHomeomorphism hj)⟩
    · rintro ⟨j,hj⟩
      exact ⟨j, ambientSignHomeomorphism.injective ((ambientSign_movingSection q.rows q.2 j).trans hj)⟩

private theorem cubicFamilyOpenInclusion_equivariant (q : CubicPlaneParameter) :
    (TopCat.isoOfHomeo (cubicFamilyOpenInvolution q)).hom ≫ cubicFamilyOpenInclusion q =
      cubicFamilyOpenInclusion q ≫ (TopCat.isoOfHomeo (cubicFamilyFibreInvolution q)).hom := by
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  rfl

/-- On parameters with the stated Jacobian containment this inclusion has a
local regular hypersurface chart at each of its points. -/
theorem cubicFamilyOpen_localNormalForm (q : CubicPlaneParameter)
    (hJ : cubicProjectiveJacobianLocus (coefficients q.rows q.2) ⊆ range (movingSectionAmbientPoint q.rows q.2))
    (x : cubicFamilyOpen q) :
    ∃ (b : Bool) (p : Fin 5) (u : ProjectivePatchIndex p → ℂ) (i : ProjectivePatchIndex p)
      (e : OpenPartialHomeomorph (ProjectivePatchIndex p → ℂ) (ProjectivePatchIndex p → ℂ)),
      projectivePatchMap b p u = x.val.val ∧ u ∈ e.source ∧
      ∀ y, projectivePatchMap b p y ∈ cubicAnalyticLocus (coefficients q.rows q.2) ↔ e y i = 0 :=
  cubic_localNormalForm_of_not_projectiveJacobian _ x.val.property (fun hx => x.property (hJ hx))

/-- The rational Deligne intersection cohomology of the compact cubic with
the two prescribed sections removed from its regular open. -/
def cubicFamilyIntersectionCohomology (q : CubicPlaneParameter) (n : ℤ) : ModuleCat.{0} ℚ :=
  rationalIntersectionCohomology (cubicFamilyOpenInclusion q) (cubicFamilyOpenInclusion_isOpenEmbedding q) 4 n

def cubicFamilyIH4Sign (q : CubicPlaneParameter) :
    cubicFamilyIntersectionCohomology q 4 ≃ₗ[ℚ] cubicFamilyIntersectionCohomology q 4 :=
  rationalIntersectionCohomologyHomeomorphism (cubicFamilyOpenInclusion q) (cubicFamilyOpenInclusion q)
    (cubicFamilyOpenInclusion_isOpenEmbedding q) (cubicFamilyOpenInclusion_isOpenEmbedding q)
    (TopCat.isoOfHomeo (cubicFamilyOpenInvolution q)) (TopCat.isoOfHomeo (cubicFamilyFibreInvolution q))
    (cubicFamilyOpenInclusion_equivariant q).symm 4 4

theorem cubicFamilyIH4Sign_involutive (q : CubicPlaneParameter) : Function.Involutive (cubicFamilyIH4Sign q) := by
  apply rationalIntersectionCohomologyHomeomorphism_involutive (cubicFamilyOpenInclusion q)
    (cubicFamilyOpenInclusion_isOpenEmbedding q) _ _ (cubicFamilyOpenInclusion_equivariant q).symm
  · apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    exact Subtype.ext (Subtype.ext (ambientSignHomeomorphism.left_inv x.val.val))
  · apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    exact Subtype.ext (ambientSignHomeomorphism.left_inv x.val)

#print axioms cubicFamilyOpen_localNormalForm
#print axioms cubicFamilyIH4Sign_involutive

end

end MumfordUpstream.CubicAmbientTopology
