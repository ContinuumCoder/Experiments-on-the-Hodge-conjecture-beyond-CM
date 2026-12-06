import MumfordUpstream.CompactInteriorOrthogonality
import MumfordUpstream.CubicWitnessInteriorOriginalLift
import MumfordUpstream.BettiPushforward
import OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.CompactCupTrace

/-! The middle pairing of the compact-support image, normalized by the
complex orientation on the regular open. -/

namespace MumfordUpstream.ProjectiveInteriorPairing

open CategoryTheory TopologicalSpace
open Mumford.Betti
open MumfordUpstream.CompactInteriorOrthogonality
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Duality.Poincare
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportCohomology
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportDualCohomology
open OAI.AlgebraicTopology.Duality.Poincare.CompactSupportExcision
open OAI.AlgebraicTopology.Duality.Poincare.ComplexManifoldTrace
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.CompactCohomologyCup.Constructions
open OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.CompactCupTrace.Constructions

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

private abbrev Q := ModuleCat.of ℚ ℚ
private abbrev top (X : Variety) := TopCat.of X.analyticSpace
private abbrev Hc (T : TopCat.{0}) (n : ℕ) := compactSupportedCohomology Q T n

variable (X : Variety) (hX : X.complexDimension = 4) (U : Opens X.analyticSpace)

private abbrev dimEq : 4 + 4 = 2 * X.complexDimension := by rw [hX]

/-- The actual map from compactly supported to ordinary middle cohomology. -/
abbrev middleForget : Hc (TopCat.of U) 4 →ₗ[ℚ]
    Basic.singularCohomology Q (TopCat.of U) 4 :=
  (compactSupportedCohomologyForget Q (TopCat.of U) 4).hom

private abbrev E := compactSupportEvaluation X.complexDimension (M := U) 4 4 (dimEq X hX)

private theorem restrict_extension (a : Hc (TopCat.of U) 4) :
    Functor.singularCohomologyPullback Q (Opens.inclusion' (X := top X) U) 4
        (interiorExtension U 4 a) = middleForget X U a := by
  let e := compactSupportOpenExtension (X := top X) U 4
  let f := compactSupportedCohomologyForget Q (top X) 4
  let g := Functor.singularCohomologyPullback Q (Opens.inclusion' (X := top X) U) 4
  change g (f (e a)) = _
  change (e ≫ f ≫ g) a = _
  exact ConcreteCategory.congr_hom (compactSupportOpenExtension_forget_restrict (T := top X) U 4) a

/-- Evaluation against a compactly supported class agrees with the
projective cup form after extending the support across the boundary. -/
theorem pairing_interiorExtension (a : X.rationalCohomology 4) (b : Hc (TopCat.of U) 4) :
    pairing X 4 4 (dimEq X hX) a (interiorExtension U 4 b) =
      E X hX U (Functor.singularCohomologyPullback Q (Opens.inclusion' (X := top X) U) 4 a) b := by
  have h := compactPairing_interiorExtension X.complexDimension U 4 4 (dimEq X hX) a b
  have hsym := pairing_middle_graded_comm X 4 (dimEq X hX) a (interiorExtension U 4 b)
  rw [show (-1 : ℚ) ^ (4 * 4) = 1 by norm_num, one_smul] at hsym
  rw [hsym]
  simpa only [compactPairing,pairing,LinearMap.comp_apply,LinearMap.dualMap_apply,
    X.poincareDuality_apply,CompactMeaning.complexManifoldOrdinaryCap_apply] using h

private theorem evaluation_comm (a b : Hc (TopCat.of U) 4) :
    E X hX U (middleForget X U a) b = E X hX U (middleForget X U b) a := by
  rw [← restrict_extension X U a, ← restrict_extension X U b, ← pairing_interiorExtension,
    ← pairing_interiorExtension]
  simpa only [show (-1 : ℚ) ^ (4 * 4) = 1 by norm_num, one_smul] using
    pairing_middle_graded_comm X 4 (dimEq X hX) (interiorExtension U 4 a) (interiorExtension U 4 b)

private theorem evaluation_ker (x : (middleForget X U).range) :
    (middleForget X U).ker ≤ (E X hX U x).ker := by
  intro a ha
  obtain ⟨b,hb⟩ := x.property
  rw [LinearMap.mem_ker] at ha ⊢
  change E X hX U x.val a = 0
  rw [← hb,evaluation_comm X hX U,ha,map_zero,LinearMap.zero_apply]

private def descendedEvaluation (x : (middleForget X U).range) :
    Module.Dual ℚ (middleForget X U).range :=
  (((middleForget X U).ker.liftQ (E X hX U x) (evaluation_ker X hX U x))).comp
    (middleForget X U).quotKerEquivRange.symm.toLinearMap

@[simp] private theorem descendedEvaluation_range (x : (middleForget X U).range)
    (a : Hc (TopCat.of U) 4) :
    descendedEvaluation X hX U x ((middleForget X U).rangeRestrict a) = E X hX U x a := by
  unfold descendedEvaluation
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe]
  change ((middleForget X U).ker.liftQ (E X hX U x) _)
    ((middleForget X U).quotKerEquivRange.symm ⟨middleForget X U a, _⟩) = _
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

/-- The canonical middle Poincaré form on the image of compact support. -/
def middlePairing : (middleForget X U).range →ₗ[ℚ] Module.Dual ℚ (middleForget X U).range where
  toFun := descendedEvaluation X hX U
  map_add' x y := by
    ext z
    obtain ⟨a,rfl⟩ := (middleForget X U).surjective_rangeRestrict z
    simp only [descendedEvaluation_range, LinearMap.add_apply, Submodule.coe_add, map_add]
  map_smul' r x := by
    ext z
    obtain ⟨a,rfl⟩ := (middleForget X U).surjective_rangeRestrict z
    simp only [descendedEvaluation_range, LinearMap.smul_apply, Submodule.coe_smul, map_smul,
      RingHom.id_apply]

theorem middlePairing_range (x : (middleForget X U).range) (a : Hc (TopCat.of U) 4) :
    middlePairing X hX U x ((middleForget X U).rangeRestrict a) = E X hX U x a :=
  descendedEvaluation_range X hX U x a

/-- The form is symmetric in degree four. -/
theorem middlePairing_comm (x y : (middleForget X U).range) :
    middlePairing X hX U x y = middlePairing X hX U y x := by
  obtain ⟨a,rfl⟩ := (middleForget X U).surjective_rangeRestrict x
  obtain ⟨b,rfl⟩ := (middleForget X U).surjective_rangeRestrict y
  rw [middlePairing_range,middlePairing_range]
  exact evaluation_comm X hX U a b

/-- The form is nondegenerate by ordinary Poincaré duality on the open. -/
theorem middlePairing_nondegenerate (x : (middleForget X U).range)
    (hx : ∀ y, middlePairing X hX U x y = 0) : x = 0 := by
  apply Subtype.ext
  have PD := Manifold.complexManifold_hasCanonicalPoincareDuality X.complexDimension (M := U)
  refine (Property.HasCanonicalPoincareDuality.cohomology_eq_iff_compactSupportEvaluation_eq
    X.complexDimension PD 4 4 (dimEq X hX) _ _).mpr ?_
  intro b
  change E X hX U x b = E X hX U 0 b
  simpa only [middlePairing_range,map_zero,LinearMap.zero_apply] using
    hx ((middleForget X U).rangeRestrict b)

/-- The descended form is given by the ordinary cup product against any
compactly supported lift, integrated with the positive complex orientation. -/
theorem middlePairing_range_trace (x : (middleForget X U).range) (b : Hc (TopCat.of U) 4) :
    middlePairing X hX U x ((middleForget X U).rangeRestrict b) =
      complexManifoldTrace X.complexDimension (M := U)
        (eqToHom (congrArg (Hc (TopCat.of U)) (dimEq X hX))
          (compactCohomologyRightCup (TopCat.of U) 4 4 x.val b)) := by
  rw [middlePairing_range]
  exact (compactCohomologyRightCup_trace X.complexDimension (M := U) 4 4
    (dimEq X hX) x.val b).symm

#print axioms middlePairing_comm
#print axioms middlePairing_nondegenerate
#print axioms middlePairing_range_trace

end
end MumfordUpstream.ProjectiveInteriorPairing
