import MumfordUpstream.CubicWitnessLineDeck
import MumfordUpstream.CubicVariationSubbundle

/-! A stratum-preserving product trivialization over the parameter
line identifies the actual Deligne intersection cohomology fibres. -/

namespace MumfordUpstream.CubicAmbientTopology

open CategoryTheory Set Filter Topology
open Mumford.CubicPlaneConfiguration Mumford.DeligneIntersectionComplex

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

private abbrev p (q : CubicBranchParameter) (t : ℂ) := (branchLineFromWitness q t).toPlaneParameter
private abbrev X (q : CubicBranchParameter) {S : Set ℂ} (s : S) := cubicWitnessLineFiber q s

private def isRegularInLineFiber (q : CubicBranchParameter) {S : Set ℂ} (s : S) (x : X q s) : Prop :=
  (cubicWitnessLineFiberHomeomorph q s x) ∈ cubicFamilyOpen (p q s.val)

/-- The exact local pairwise consequence of a stratum-preserving
topological product over the base. -/
def CubicLineRegularPairwiseTrivial (q : CubicBranchParameter) (S : Set ℂ) : Prop :=
  ∀ s : S, ∀ᶠ t : S in 𝓝 s,
    ∃ h : X q s ≃ₜ X q t, ∀ x, isRegularInLineFiber q s x ↔ isRegularInLineFiber q t (h x)

private def transportToCubic (q : CubicBranchParameter) {S : Set ℂ} {s t : S} (h : X q s ≃ₜ X q t) :
    CubicFamilyFibre (p q s.val) ≃ₜ CubicFamilyFibre (p q t.val) :=
  (cubicWitnessLineFiberHomeomorph q s).symm.trans (h.trans (cubicWitnessLineFiberHomeomorph q t))

/-- Every stratum-preserving homeomorphism produced by the first
isotopy lemma yields a linear comparison of the actual compact
intersection cohomology, using the literal open inclusions. -/
def cubicWitnessLineIHComparison (q : CubicBranchParameter) {S : Set ℂ} {s t : S}
    (h : X q s ≃ₜ X q t) (hReg : ∀ x, isRegularInLineFiber q s x ↔ isRegularInLineFiber q t (h x))
    (n : ℤ) :
    cubicFamilyIntersectionCohomology (p q s.val) n ≃ₗ[ℚ] cubicFamilyIntersectionCohomology (p q t.val) n := by
  let H := transportToCubic q h
  have he (x : CubicFamilyFibre (p q s.val)) :
      x ∈ cubicFamilyOpen (p q s.val) ↔ H x ∈ cubicFamilyOpen (p q t.val) := by
    have z := hReg ((cubicWitnessLineFiberHomeomorph q s).symm x)
    change (cubicWitnessLineFiberHomeomorph q s)
        ((cubicWitnessLineFiberHomeomorph q s).symm x) ∈ cubicFamilyOpen (p q s.val) ↔
      H x ∈ cubicFamilyOpen (p q t.val) at z
    rwa [Homeomorph.apply_symm_apply] at z
  let U : TopCat.of (cubicFamilyOpen (p q s.val)) ≅ TopCat.of (cubicFamilyOpen (p q t.val)) :=
    TopCat.isoOfHomeo (H.subtype he)
  let E : cubicFamilyTop (p q s.val) ≅ cubicFamilyTop (p q t.val) := TopCat.isoOfHomeo H
  exact rationalIntersectionCohomologyHomeomorphism
    (cubicFamilyOpenInclusion (p q s.val)) (cubicFamilyOpenInclusion (p q t.val))
    (cubicFamilyOpenInclusion_isOpenEmbedding (p q s.val)) (cubicFamilyOpenInclusion_isOpenEmbedding (p q t.val))
    U E (by ext x; rfl) 4 n

theorem cubicWitnessLineIH_finrank_locallyConstant (q : CubicBranchParameter) (S : Set ℂ)
    (h : CubicLineRegularPairwiseTrivial q S) (n : ℤ) :
    IsLocallyConstant (fun s : S => Module.finrank ℚ (cubicFamilyIntersectionCohomology (p q s.val) n)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro s
  filter_upwards [h s] with t ht
  obtain ⟨e,he⟩ := ht
  exact (cubicWitnessLineIHComparison q e he n).finrank_eq.symm

#print axioms cubicWitnessLineIHComparison
#print axioms cubicWitnessLineIH_finrank_locallyConstant

end
end MumfordUpstream.CubicAmbientTopology
