import MumfordUpstream.SaitoProjectiveAnalyticIHVariation
import MumfordUpstream.CubicWitnessLineHodgeVariation
import MumfordUpstream.CubicBranchIntegralOpen

/-! Apply the classical projective Hodge module variation to the
actual certified cubic family and its geometric involution. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Set Topology TopologicalSpace
open MvPolynomial
open Mumford.Cubic Mumford.CubicPlaneConfiguration Mumford.DeligneIntersectionComplex
open MumfordUpstream.CubicAlgebraicAmbient MumfordUpstream.CubicAmbientSeparation
open MumfordUpstream.CubicAmbientScroll MumfordUpstream.CubicCompactPivotChart
open MumfordUpstream.CubicRelativePurity
open MumfordUpstream.ProjectiveAnalyticHypersurfacePresentation
open MumfordUpstream.MarkedWhitneyHypersurfaceFamily MumfordUpstream.HodgeFiltrationVariation
open MumfordUpstream.SaitoProjectiveAnalyticIHVariation
open MumfordUpstream.CubicWitnessIrreducible
open OAI.LinearAlgebra.Foundations.HodgeStructureOf.HodgeStructure
open scoped Manifold ContDiff

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local instance certifiedLineAmbientT2 : T2Space CompactAmbient := compactAmbient_t2Space
local instance certifiedLineAmbientCompact : CompactSpace CompactAmbient := compactAmbient_compactSpace
local instance certifiedLineAmbientMetric : MetrizableSpace CompactAmbient := compactAmbient_metrizableSpace

/-- The fixed smooth ambient projective scheme, with its exact
algebraic affine chart realization. -/
def cubicAmbientProjectiveAlgebraicAtlas : ProjectiveAlgebraicAtlas CompactAmbient 5 where
  algebraic := compactAmbientSchemeOver
  presentation := by
    change Nonempty (OAI.AlgebraicGeometry.Foundations.Scheme.SmoothProjective.ProjectivePresentation
      _ (CubicAlgebraicBaseProjection.cubicAmbientProjection ≫ OAI.PiExponent.ProjectiveLine.structureMap ℂ))
    rw [← CubicWitnessFiniteAffineAmbient.cubicAmbient_structure_eq]
    exact cubicAmbient_projectivePresentation
  points := compactAmbientPointHomeomorph
  chart c hc := by
    obtain ⟨a,rfl⟩ := hc
    let e := (modelToPatch a.2).trans (pivotCoordinatesEquiv a.2)
    refine ⟨_,inferInstance,e,ambientPivotAffineOver a.1 a.2,inferInstance,fun x _ => ?_⟩
    rw [ambientAnalyticChart_symm_apply]
    change compactAmbientPointHomeomorph (projectivePatchMap a.1 a.2 (modelToPatch a.2 x)) = _
    exact (ambientPivotAffineOver_point a.1 a.2 (modelToPatch a.2 x)).symm

private abbrev cubicSections (q : CubicPlaneParameter) :=
  movingSectionAmbientPoint q.rows q.2

/-- The Saito readout on the same compact Deligne complex already used
on the moving cubic. -/
def cubicFamilyHodgeOfSaito (H : AbsoluteIntersectionHodgeReadout) (q : CubicPlaneParameter) :
    Pure (cubicFamilyIntersectionCohomology q 4) 4 :=
  H cubicAmbientProjectiveAlgebraicAtlas (cubicAnalyticLocus (coefficients q.rows q.2)) (cubicSections q)

theorem certifiedLineIHVariation_of_Saito
    (H : AbsoluteIntersectionHodgeReadout)
    (e : EyralOkaIsolatedNewtonWhitneyB) (iso : ThomFirstIsotopyForMarkedHypersurfaces)
    (saito : SaitoAnalyticProjectiveIHDirectImage H) :
    CertifiedLineIHVariation (cubicFamilyHodgeOfSaito H) := by
  intro q S hS hGood
  let K := cubicWitnessLine_markedWhitneyCharts e hS q hGood
  let P := cubicWitnessLine_stratifiedProducts_of_Thom e iso hS q hGood
  let σ := ambientSignHomeomorphism
  have hσ : Function.Involutive σ := by
    intro x
    exact ambientSignHomeomorphism.left_inv x
  have hX (s : S) (x : CompactAmbient) :
      (s,x) ∈ cubicWitnessLineTotal q S ↔ (s,σ x) ∈ cubicWitnessLineTotal q S :=
    (ambientSign_mem_cubicAnalyticLocus_iff _ x).symm
  have hP (s : S) (j : Fin 2) : σ (sectionPoint q s j) = sectionPoint q s j :=
    ambientSign_movingSection (branchLineFromWitness q s.val).rows (branchLineFromWitness q s.val).gamma j
  exact saito cubicAmbientProjectiveAlgebraicAtlas (sectionPoint q) K P σ
    (ambientSignHomeomorphism_contMDiff ω) hσ hX hP

/-- On one absolute principal open, the actual cubic has precisely
the two certified Newton singularities, is integral in both chart
presentations, and has only middle Hodge type in its odd IH group. -/
theorem exists_integral_branch_open_odd_type22_of_Saito
    (H : AbsoluteIntersectionHodgeReadout)
    (e : EyralOkaIsolatedNewtonWhitneyB) (iso : ThomFirstIsotopyForMarkedHypersurfaces)
    (saito : SaitoAnalyticProjectiveIHDirectImage H)
    (hZero : pureFiltration (cubicFamilyHodgeOfSaito H cubicWitnessPlaneParameter) 3 ⊓
      cubicFamilyOddIH4 cubicWitnessPlaneParameter = ⊥) :
    ∃ d : MvPolynomial CubicBranchParameterIndex ℂ, d ≠ 0 ∧
      ∀ t : CubicBranchParameter, eval t d ≠ 0 →
        Function.Injective t.points ∧ t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
        cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) = range (movingSectionAmbientPoint t.rows t.gamma) ∧
        (∀ b, cubicIrreducibilityTest (coefficients t.rows t.gamma) b ≠ 0) ∧
        ∀ x : cubicFamilyIntersectionCohomology t.toPlaneParameter 4,
          cubicFamilyIH4Sign t.toPlaneParameter x = -x → x ∈ (cubicFamilyHodgeOfSaito H t.toPlaneParameter).hodgeClasses 2 := by
  obtain ⟨d,hd,hD⟩ := exists_branchIntegralTwoSection_Newton_principalOpen
  have hGood (t : CubicBranchParameter) (ht : eval t d ≠ 0) :
      Function.Injective t.points ∧ t.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
      cubicProjectiveJacobianLocus (coefficients t.rows t.gamma) = range (movingSectionAmbientPoint t.rows t.gamma) :=
    ⟨(hD t ht).1,(hD t ht).2.1,(hD t ht).2.2.1⟩
  refine ⟨d,hd,fun t ht => ⟨(hD t ht).1,(hD t ht).2.1,(hD t ht).2.2.1,(hD t ht).2.2.2,?_⟩⟩
  exact branchAbsolute_odd_type22_of_witnessLineVariations d hGood _ (certifiedLineIHVariation_of_Saito H e iso saito)
    hZero t ht

#print axioms certifiedLineIHVariation_of_Saito
#print axioms exists_integral_branch_open_odd_type22_of_Saito

/-- Specializing the joint principal open to a branch configuration
gives the fibre statement for each positive power of the Gaussian
parameter, with finitely many exceptions. -/
theorem exists_periodRestriction_cofinite_odd_type22_of_Saito
    (H : AbsoluteIntersectionHodgeReadout)
    (e : EyralOkaIsolatedNewtonWhitneyB) (iso : ThomFirstIsotopyForMarkedHypersurfaces)
    (saito : SaitoAnalyticProjectiveIHDirectImage H)
    (hZero : pureFiltration (cubicFamilyHodgeOfSaito H cubicWitnessPlaneParameter) 3 ⊓
      cubicFamilyOddIH4 cubicWitnessPlaneParameter = ⊥) :
    ∃ r : PeriodBranchRestriction, ∀ (t : CubicBranchParameter), r.certifies t →
      ∀ m : ℕ, 0 < m → ∃ bad : Set ℂ, bad.Finite ∧ ∀ c ∉ bad,
        let u : CubicBranchParameter := Sum.elim t.points (fun _ => c ^ m)
        c ≠ 0 ∧ Function.Injective u.points ∧ u.toPlaneParameter ∈ certifiedCubicPlaneParameters ∧
          cubicProjectiveJacobianLocus (coefficients u.rows u.gamma) = range (movingSectionAmbientPoint u.rows u.gamma) ∧
          ∀ x : cubicFamilyIntersectionCohomology u.toPlaneParameter 4,
            cubicFamilyIH4Sign u.toPlaneParameter x = -x → x ∈ (cubicFamilyHodgeOfSaito H u.toPlaneParameter).hodgeClasses 2 := by
  obtain ⟨d,hd,hD⟩ := exists_branchIntegralTwoSection_Newton_principalOpen
  exact exists_periodRestriction_cofinite_odd_type22_of_IHVariations d hd
    (fun t ht => ⟨(hD t ht).1,(hD t ht).2.1,(hD t ht).2.2.1⟩)
    (cubicFamilyHodgeOfSaito H) (certifiedLineIHVariation_of_Saito H e iso saito) hZero

#print axioms exists_periodRestriction_cofinite_odd_type22_of_Saito

end
end MumfordUpstream.CubicAmbientTopology
