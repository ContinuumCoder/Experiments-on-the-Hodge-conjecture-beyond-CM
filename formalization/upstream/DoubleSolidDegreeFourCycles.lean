import MumfordUpstream.MumfordNativePolarization
import MumfordUpstream.BettiProjectionFormula
import MumfordUpstream.GeometricCorrespondences
import OAI.AlgebraicGeometry.HodgeConjecture.DegreeTwo.Algebraicity
import OAI.AlgebraicTopology.Kunneth.ProjectiveFinitenessLe

/-! Degree-four cycle classes for the threefold corrections. The
degree-two Lefschetz theorem and the actual cup product suffice. -/

namespace Mumford.Betti

open Module OAI.AlgebraicGeometry OAI.AlgebraicGeometry.ComplexMultiplication
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open HodgeComparison.ProjectiveCurvatureIntegration.CM.Construction
open Mumford.GeometricCorrespondences

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- If degree two is of type (1,1) and the divisor cup to degree
four is onto, the actual rational codimension-two cycle class map
is onto. -/
theorem degreeFourCycleClass_surjective_of_divisorLefschetz
    (X : Mumford.Betti.Variety)
    (hHodge : ∀ a : X.rationalCohomology 2, X.IsRationalHodgeClass 1 a)
    (hLefschetz : Function.Surjective (evenCup X 1 1 (fubiniStudyClassQ X))) :
    Function.Surjective (X.rationalCycleClass 2) := by
  intro x
  obtain ⟨a,ha⟩ := hLefschetz x
  have hDiv (a : X.rationalCohomology 2) (h : X.IsRationalHodgeClass 1 a) :
      a ∈ X.geometricAlgebraicClasses 1 :=
    HodgeConjecture.DegreeTwo.Algebraicity.CM.degree_two_algebraicity_unconditional X a h
  have h := evenCup_preserves_algebraic X 1 1 (fubiniStudyClassQ X) a
    (hDiv _ (hHodge _)) (hDiv _ (hHodge _))
  rw [ha] at h
  obtain ⟨z,hz⟩ := h
  refine ⟨z,?_⟩
  rw [CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric]
  exact hz

/-- On a projective threefold whose second Betti number is one, a
divisor with nonzero cubic intersection gives the entire rational
degree-four group. -/
theorem degreeFourCycleClass_surjective_of_rankOneDivisor
    (X : Mumford.Betti.Variety) (hX : X.complexDimension = 3)
    (hrank : finrank ℚ (X.rationalCohomology 2) = 1)
    (D : RationalDimensionCycle X 1)
    (hCube : pairing X 4 2 (by simp [hX])
      (evenCup X 1 1 (X.rationalCycleClass 1 D) (X.rationalCycleClass 1 D))
      (X.rationalCycleClass 1 D) ≠ 0) :
    Function.Surjective (X.rationalCycleClass 2) := by
  let l := X.rationalCycleClass 1 D
  let a := evenCup X 1 1 l l
  let B := pairingLinear X 4 2 (by simp [hX])
  have hCube' : B a l ≠ 0 := hCube
  have hl : l ≠ 0 := by
    intro h
    exact hCube' (by rw [h,map_zero])
  let : FiniteDimensional ℚ (X.rationalCohomology 2) :=
    OAI.AlgebraicTopology.Kunneth.ProjectiveFinitenessLe.Construction.ProjectiveFiniteness.integralProjective_cohomology_finite X 2
  have hSpan : ℚ ∙ l = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_singleton hl,hrank])
  have hlAlg : l ∈ X.geometricAlgebraicClasses 1 := by
    refine ⟨D,?_⟩
    dsimp only [l]
    rw [CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric]
  have haAlg : a ∈ X.geometricAlgebraicClasses 2 := evenCup_preserves_algebraic X _ _ _ _ hlAlg hlAlg
  intro u
  let c := B u l / B a l
  have hu : u = c • a := by
    apply eq_of_pairing_eq X 4 2 (by simp [hX])
    intro v
    have hv : v ∈ ℚ ∙ l := hSpan.symm ▸ Submodule.mem_top
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp hv
    change B u v = B (c • a) v
    have he : B u l = c • B a l := (div_mul_cancel₀ (B u l) hCube').symm
    rw [← hs,map_smul,map_smul,show B (c • a) = c • B a from map_smul B c a,
      LinearMap.smul_apply,he]
  have huAlg : u ∈ X.geometricAlgebraicClasses 2 := hu.symm ▸ Submodule.smul_mem _ c haAlg
  obtain ⟨z,hz⟩ := huAlg
  refine ⟨z,?_⟩
  rw [CycleClass.Thom.GeometricTrace.Constructions.HigherThom.rationalCycleClassMap_eq_geometric]
  exact hz

#print axioms degreeFourCycleClass_surjective_of_divisorLefschetz
#print axioms degreeFourCycleClass_surjective_of_rankOneDivisor

end
end Mumford.Betti
