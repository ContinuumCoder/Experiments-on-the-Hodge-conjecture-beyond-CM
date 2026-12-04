import MumfordUpstream.CurveRetractionKernel
import MumfordUpstream.SupportedHodgeMapExtension

/-! # The supported kernel on the pulled-back normalized subspace -/

namespace Mumford.Betti

open OAI.AlgebraicGeometry
open OAI.AlgebraicGeometry.Albanese.HodgeComparisonIs.CM.Construction
open OAI.AlgebraicGeometry.CycleClass.Geometric.DimensionCycles
open OAI.AlgebraicGeometry.ComplexMultiplication WeightOne.CM
open Mumford.GeometricCorrespondences

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {I : Type} [Fintype I] [DecidableEq I] {C : I → Variety} {X A : Variety}
variable {U : Type*} [AddCommGroup U] [Module ℚ U]

omit [DecidableEq I] in
/-- If the support cycles generate the given subspace and the pullback
of its middle cup pairing is nondegenerate, their transposes detect
that subspace. No pairing on the entire support image is needed. -/
theorem sumTranspose_injective_on_generated_subspace
    (Z : ∀ i, CurveCorrespondence (C i) X) (hX : X.complexDimension = 5)
    (i : U →ₗ[ℚ] X.rationalCohomology 5)
    (hgen : ∀ x, i x ∈ (sumForward Z).range)
    (hND : ∀ x : U, (∀ y : U,
      pairing X 5 5 (by simp [hX]) (i y) (i x) = 0) → x = 0) :
    Function.Injective ((sumTranspose Z).comp i) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro x hx
  have hz : sumTranspose Z (i x) = 0 := LinearMap.mem_ker.mp hx
  change x = 0
  apply hND
  intro y
  obtain ⟨a,ha⟩ := hgen y
  change pairingLinear X 5 5 (by simp [hX]) (i y) (i x) = 0
  rw [← ha, sum_adjoint Z hX, hz, map_zero]

omit [DecidableEq I] in
/-- A projected span of the curve actions still detects the subspace
when the adjoint fixes the classes being tested. The curve cycles
themselves may be used before applying the projector. -/
theorem sumTranspose_injective_on_projected_subspace
    (Z : ∀ j, CurveCorrespondence (C j) X) (hX : X.complexDimension = 5)
    (i : U →ₗ[ℚ] X.rationalCohomology 5)
    (P A : Module.End ℚ (X.rationalCohomology 5))
    (hAdj : ∀ x y, pairing X 5 5 (by simp [hX]) (P x) y =
      pairing X 5 5 (by simp [hX]) x (A y))
    (hFix : ∀ x, A (i x) = i x)
    (hgen : ∀ x, i x ∈ (P.comp (sumForward Z)).range)
    (hND : ∀ x : U, (∀ y : U,
      pairing X 5 5 (by simp [hX]) (i y) (i x) = 0) → x = 0) :
    Function.Injective ((sumTranspose Z).comp i) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro x hx
  have hz : sumTranspose Z (i x) = 0 := LinearMap.mem_ker.mp hx
  change x = 0
  apply hND
  intro y
  obtain ⟨a,ha⟩ := hgen y
  rw [← ha,LinearMap.comp_apply,hAdj,hFix]
  change pairingLinear X 5 5 (by simp [hX]) (sumForward Z a) (i x) = 0
  rw [sum_adjoint Z hX,hz,map_zero]

/-- Construct the kernel on the actual copy of the normalized source
in the fivefold. It suffices for the transpose curve maps to be
injective and of the required Hodge type on that copy. -/
theorem exists_curveTranspose_kernel_on_subspace [∀ i, PathConnectedSpace (C i).analyticSpace]
    [PathConnectedSpace X.analyticSpace] [PathConnectedSpace A.analyticSpace]
    (Z : ∀ i, CurveCorrespondence (C i) X) (hX : X.complexDimension = 5)
    (H : WeightOneHodgeStructure U) (K : WeightOneHodgeStructure (CurveCohomology C))
    (J : WeightOneHodgeStructure (A.rationalCohomology 1))
    (Kᵢ : ∀ i, WeightOneHodgeStructure ((C i).rationalCohomology 1))
    (hcanonical : ∀ i, IsCanonicalH1 (C i) (Kᵢ i)) (hJ : IsCanonicalH1 A J)
    (hTypes : ∀ x : Complexification (CurveCohomology C),
      x ∈ K.holomorphic ↔ ∀ i, (LinearMap.proj i).baseChange ℂ x ∈ (Kᵢ i).holomorphic)
    (PU : CM.Polarization.WeightOnePolarization K) (hPU : PU.form = curvePairing Z)
    (i : U →ₗ[ℚ] X.rationalCohomology 5)
    (hδ : IsHodgeMap H K ((sumTranspose Z).comp i))
    (hδinj : Function.Injective ((sumTranspose Z).comp i))
    (f : U →ₗ[ℚ] A.rationalCohomology 1) (hf : IsHodgeMap H J f)
    (n : ℕ) (hA : 1 + n = 2 * A.complexDimension) :
    ∃ z : RationalDimensionCycle (nativeProduct X A) 3,
      (rationalGradedCycleAction (nativeProductFst X A) (nativeProductSnd X A) 3 5 1 n
        (by rw [nativeProduct_dim, hX]; omega) hA z).comp i = f := by
  obtain ⟨u,hu,hu'⟩ := exists_hodgeMap_extension_of_injective H K J PU
    ((sumTranspose Z).comp i) hδinj hδ f hf
  obtain ⟨z,hz⟩ := exists_curveTranspose_kernel_of_hodgeMap Z hX K J Kᵢ hcanonical hJ hTypes PU hPU u hu n hA
  exact ⟨z, (congrArg (fun g => g.comp i) hz).trans ((LinearMap.comp_assoc _ _ _).trans hu')⟩

#print axioms sumTranspose_injective_on_generated_subspace
#print axioms sumTranspose_injective_on_projected_subspace
#print axioms exists_curveTranspose_kernel_on_subspace

end

end Mumford.Betti
