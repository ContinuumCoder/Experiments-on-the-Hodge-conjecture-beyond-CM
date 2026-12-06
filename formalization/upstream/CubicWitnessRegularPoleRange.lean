import MumfordUpstream.CubicRegularAmbientBetti
import MumfordUpstream.CubicWitnessIntrinsicPoleKernel

/-! The connecting class on the original regular ambient pair
determines the constrained-pole representative of the intrinsic class. -/

namespace MumfordUpstream.CubicIntrinsicOddComplement

open CategoryTheory TopologicalSpace
open CubicProjectiveTopology CubicAmbientTopology CubicRegularAmbient CubicIntrinsicIHRelativeDeck
open OAI.AlgebraicGeometry.CycleClass.Geometric.LocalHomology.Cycles
open OAI.AlgebraicTopology.Cohomology.Singular
open OAI.AlgebraicTopology.Cohomology.Singular.RelativeSequence

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev C := ModuleCat.of ℂ ℂ
private abbrev j := ambientRegularOpen.inclusion'
private abbrev O := (ambientComplement : Set ambientTop)
private abbrev U := j ⁻¹' O
private abbrev k := subspaceMap j (A := U) (B := O) (fun _ hx => hx)
private abbrev M := relativeSingularCohomologyMap C j (A := U) (B := O) (fun _ hx => hx) 6

theorem witnessIntrinsicOdd_mem_pole_range_of_originalRegularBoundary
    (x : compactWitnessOddIH4) (v : WitnessPoleHypercohomology5)
    (c : ℂ) (hc : c ≠ 0)
    (h : relativeCohomologyConnecting C ambientRegularTop U 5
        (Functor.singularCohomologyPullback C k 5 (ambientPoleToComplementBetti v)) =
      c • M (compactIntrinsicComplexIH4ToRelative x.val)) :
    (compactIntrinsicOddIH4ToComplement x).val ∈ ambientPoleToComplementBetti.hom.range := by
  letI : IsIso M := ambientCubicRelativeRestriction_isIso ℂ 6 (by decide)
  have hM : Function.Injective M.hom := (ModuleCat.mono_iff_injective M).mp inferInstance
  have hNat := relativeCohomologyConnecting_naturality C j (A := U) (B := O) (fun _ hx => hx) 5
  have hv := ConcreteCategory.congr_hom hNat (ambientPoleToComplementBetti v)
  change M (ambientPoleToRelativeBetti v) = relativeCohomologyConnecting C ambientRegularTop U 5
    (Functor.singularCohomologyPullback C k 5 (ambientPoleToComplementBetti v)) at hv
  have hScaled : ambientPoleToRelativeBetti v = c • compactIntrinsicComplexIH4ToRelative x.val := by
    apply hM
    exact (hv.trans h).trans (map_smul M.hom c (compactIntrinsicComplexIH4ToRelative x.val)).symm
  refine ⟨c⁻¹ • v, (compactIntrinsicOddIH4ToComplement_lift_iff x _).mpr ?_⟩
  rw [map_smul,hScaled,smul_smul,inv_mul_cancel₀ hc,one_smul]

#print axioms witnessIntrinsicOdd_mem_pole_range_of_originalRegularBoundary

end
end MumfordUpstream.CubicIntrinsicOddComplement
